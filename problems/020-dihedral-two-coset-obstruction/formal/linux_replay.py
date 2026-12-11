"""Linux memory admission and optional CPU-limited Lean replay measurements."""

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import subprocess
from time import monotonic


MIB = 1024 * 1024
SYSTEM_RESERVE_MIB = 2048
PEAK_MARGIN_MIB = 1024
LEAN_MAX_MIB = 8192
AUDIT_RESERVE_SECONDS = 240
MODULE_WALL_LIMIT_SECONDS = 180
GNU_TIME = Path("/usr/bin/time")
PILOTS = ("OneOverlap31Part00", "OneOverlap31Part08")

# The completed Windows replay provides workload weights, not Linux timings.
WINDOWS_PART_SECONDS = (
    42.4, 64.6, 64.3, 63.1, 64.2, 63.6, 63.9, 62.8,
    66.0, 64.4, 64.4, 61.1, 60.8, 61.1, 60.4, 59.4,
    47.8, 47.6, 48.2, 48.1, 47.6, 50.8, 50.4, 50.0,
    50.3, 50.7, 55.5, 53.6, 54.6, 53.7, 54.9, 54.7,
    53.5, 54.0, 53.8, 53.6, 53.0, 53.3, 54.4, 54.4,
    54.3, 62.1, 62.4, 62.4, 61.7, 62.0, 47.4, 48.3,
    48.0, 48.9, 47.4, 47.3, 48.8, 49.1, 47.3, 48.0,
    46.9, 47.2, 47.9, 47.0, 48.1, 46.2, 45.9, 46.4,
)
PART_WEIGHTS = {f"OneOverlap31Part{index:02d}": seconds
                for index, seconds in enumerate(WINDOWS_PART_SECONDS)}


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def record(event, **values):
    print("LEAN_REPLAY " + json.dumps(dict(event=event, **values), sort_keys=True), flush=True)


def move_pilots_first(sources, imports_of):
    by_name = {source.stem: source for source in sources}
    first = next(index for index, source in enumerate(sources) if source.stem in PART_WEIGHTS)
    pilots = [by_name[name] for name in PILOTS]
    ready = {source.stem for source in sources[:first]}
    for pilot in pilots:
        if imports_of(pilot) & (by_name.keys() - ready):
            raise ValueError(f"cannot move {pilot.stem} ahead of an unchecked dependency")
        ready.add(pilot.stem)
    return sources[:first] + pilots + [source for source in sources[first:] if source not in pilots]


def mount_path(field):
    return re.sub(r"\\([0-7]{3})", lambda match: chr(int(match[1], 8)), field)


def memory_headroom(proc=Path("/proc"), filesystem=Path("/")):
    match = re.search(r"^MemAvailable:\s+(\d+) kB$", (proc / "meminfo").read_text(), re.MULTILINE)
    if not match:
        raise ValueError("cannot establish Linux memory headroom from MemAvailable")
    host = int(match[1]) * 1024
    limits = []
    mounts = []
    for line in (proc / "self/mountinfo").read_text().splitlines():
        before, after = line.split(" - ", 1)
        fields = before.split()
        fs_type, _, options = after.split()
        if fs_type == "cgroup2" or (fs_type == "cgroup" and "memory" in options.split(",")):
            mounts.append((fs_type, PurePosixPath(mount_path(fields[3])),
                           filesystem / mount_path(fields[4]).lstrip("/")))

    for line in (proc / "self/cgroup").read_text().splitlines():
        hierarchy, controllers, group = line.split(":", 2)
        if hierarchy == "0" and not controllers:
            fs_type, limit_file, usage_file = "cgroup2", "memory.max", "memory.current"
        elif "memory" in controllers.split(","):
            fs_type, limit_file, usage_file = "cgroup", "memory.limit_in_bytes", "memory.usage_in_bytes"
        else:
            continue
        group = PurePosixPath(group)
        if not group.is_absolute() or ".." in group.parts:
            raise ValueError(f"unresolved {fs_type} process membership: {group}")
        found = False
        for kind, mount_root, mount in mounts:
            if kind != fs_type:
                continue
            if group.is_relative_to(mount_root):
                current = mount / group.relative_to(mount_root).as_posix()
            elif group == PurePosixPath("/"):
                current = mount  # The namespace can expose its own cgroup as /.
            else:
                continue
            if not current.is_dir():
                continue
            found = True
            while True:
                try:
                    raw_limit = (current / limit_file).read_text().strip()
                except FileNotFoundError:
                    if fs_type != "cgroup2":
                        raise
                    raw_limit = "max"  # v2 omits memory.max at the actual root.
                if raw_limit != "max" and int(raw_limit) < 1 << 60:
                    limits.append(max(0, int(raw_limit) - int((current / usage_file).read_text())))
                if current == mount:
                    break
                current = current.parent
        if not found:
            raise ValueError(f"cannot establish memory headroom for {fs_type} membership {group}")
    return host, min(limits, default=None)


def memory_ceiling(host, cgroup):
    available = min(host, cgroup) if cgroup is not None else host
    ceiling = min(LEAN_MAX_MIB, available // MIB - SYSTEM_RESERVE_MIB)
    if ceiling <= PEAK_MARGIN_MIB:
        raise ValueError("insufficient Linux memory for Lean and the required reserve")
    return ceiling


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def live_lean_usage(timer_pid):
    # GNU time forks one Lean process. Its stat CPU includes the process's threads.
    timer = Path(f"/proc/{timer_pid}")
    lean_pids = (timer / f"task/{timer_pid}/children").read_text().split()
    if not lean_pids:
        return 0.0, 0
    lean = Path(f"/proc/{lean_pids[0]}")
    fields = (lean / "stat").read_text().rsplit(")", 1)[1].split()
    cpu = (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK")
    peak = re.search(r"^VmHWM:\s+(\d+) kB$", (lean / "status").read_text(), re.MULTILINE)
    return cpu, int(peak[1]) if peak else 0


def stop_module(process):
    if process.poll() is None:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()


class LinuxReplay:
    def __init__(self, budget_minutes):
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        self.initial_cpu = child_cpu()
        self.budget_minutes = budget_minutes
        self.part_times = {}
        self.last_ceiling = None
        if self.budget_minutes is not None:
            version = subprocess.check_output([GNU_TIME, "--version"], text=True)
            if "GNU Time" not in version and "GNU time" not in version:
                raise ValueError("the measured Linux replay requires GNU time at /usr/bin/time")

    def used_cpu(self):
        return child_cpu() - self.initial_cpu

    def command(self, lean):
        host, cgroup = memory_headroom()
        ceiling = memory_ceiling(host, cgroup)
        if ceiling != self.last_ceiling:
            record("memory", ceiling_mib=ceiling, host_available_mib=host // MIB,
                   cgroup_headroom_mib=None if cgroup is None else cgroup // MIB,
                   reserve_mib=SYSTEM_RESERVE_MIB)
            self.last_ceiling = ceiling
        return [lean, "-j1", f"-M{ceiling}", "-DwarningAsError=true"], ceiling

    def admit(self, pending, audit_reserve=AUDIT_RESERVE_SECONDS):
        if self.budget_minutes is None:
            return
        remaining = sum(PART_WEIGHTS.get(source.stem, 0) for source in pending)
        reference_done = sum(PART_WEIGHTS[module] for module in self.part_times)
        estimate = remaining * sum(self.part_times.values()) / reference_done if reference_done else 0
        projected = self.used_cpu() + estimate + audit_reserve
        record("budget", measured_cpu_s=round(self.used_cpu(), 2), remaining_shard_cpu_s=round(estimate, 2),
               reserve_cpu_s=audit_reserve, projected_cpu_s=round(projected, 2), cap_cpu_min=self.budget_minutes)
        if projected / 60 > self.budget_minutes:
            raise ValueError(f"projected replay requires {projected / 60:.1f} CPU minutes, above the "
                             f"{self.budget_minutes:g}-minute budget")

    def build_module(self, command, source, artifact, env, ceiling):
        arguments = [*command, "-o", artifact, source.name]
        if self.budget_minutes is None:
            subprocess.run(arguments, cwd=source.parent, env=env, check=True)
            return

        timing = artifact.with_suffix(".time")
        record("module-start", module=source.stem, source_sha256=sha256(source), ceiling_mib=ceiling)
        start, previous_cpu = monotonic(), self.used_cpu()
        peak_limit_kib = (ceiling - PEAK_MARGIN_MIB) * 1024
        stop, live_cpu, live_peak = None, 0.0, 0
        with subprocess.Popen([GNU_TIME, "--quiet", "-f", "%U %S %M %e", "-o", timing, *arguments],
                              cwd=source.parent, env=dict(env, LC_ALL="C"), start_new_session=True) as process:
            try:
                while process.poll() is None:
                    try:
                        process.wait(timeout=0.25)
                    except subprocess.TimeoutExpired:
                        try:
                            sample_cpu, sample_peak = live_lean_usage(process.pid)
                        except (FileNotFoundError, ProcessLookupError):
                            sample_cpu, sample_peak = 0.0, 0
                        live_cpu, live_peak = max(live_cpu, sample_cpu), max(live_peak, sample_peak)
                        if live_peak > peak_limit_kib:
                            stop = "live RSS exceeded Lean ceiling minus 1024 MiB"
                        elif (previous_cpu + live_cpu) / 60 >= self.budget_minutes:
                            stop = "live module CPU exhausted the replay budget"
                        elif monotonic() - start >= MODULE_WALL_LIMIT_SECONDS:
                            stop = "module reached the 180-second wall limit"
                        if stop:
                            stop_module(process)
            except BaseException:
                stop_module(process)
                raise
            code = process.returncode

        if timing.is_file() and timing.stat().st_size:
            user, system, peak, elapsed = map(float, timing.read_text().splitlines()[-1].split())
        else:
            user, system, peak, elapsed = None, None, live_peak, monotonic() - start
        cpu = user + system if user is not None else max(live_cpu, self.used_cpu() - previous_cpu)
        if peak > peak_limit_kib and not stop:
            stop = "measured RSS exceeded Lean ceiling minus 1024 MiB"
        record("module-result", module=source.stem, returncode=code, user_cpu_s=user, system_cpu_s=system,
               cpu_s=round(cpu, 2), peak_rss_kib=int(peak), wall_s=round(elapsed, 2), stop=stop,
               object_sha256=sha256(artifact) if code == 0 and artifact.is_file() else None,
               measurement="GNU time" if user is not None else "live /proc and child CPU")
        if stop:
            raise ValueError(f"{source.stem}: {stop}")
        if code:
            raise subprocess.CalledProcessError(code, arguments)
        if user is None:
            raise ValueError(f"GNU time did not emit the successful receipt for {source.stem}")
        if source.stem in PART_WEIGHTS:
            self.part_times[source.stem] = cpu
