"""Inspect saved Linux replay diagnostics. Never run a compiler or certify a proof."""
import argparse
import json
import math
from pathlib import Path
import re


def measure(resources, log, *, workers, limit_mib, available_mib=None, watch=()):
    """workers counts concurrent compiler processes. GNU time reports no group peak."""
    for value in (workers, limit_mib, available_mib):
        if value is not None and value <= 0:
            raise ValueError("Resource counts and sizes must be positive")
    fields = {}
    for name in ("wall_seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_kib"):
        values = re.findall(rf"^{name}=(.+)$", resources, re.M)
        if not values:
            continue
        if len(values) != 1:
            raise ValueError(f"Mixed measurements for {name}")
        value = (int if name == "peak_rss_kib" else float)(values[0])
        if value < 0 or not math.isfinite(value):
            raise ValueError(f"Invalid {name}")
        fields[name] = value
    rows = re.findall(r"^(\d+)/(\d+) (\S+) ([0-9.]+)s(?:\s|$)", log, re.M)
    sizes = {int(row[1]) for row in rows}
    expected = next(iter(sizes), None)
    timings = {row[2]: float(row[3]) for row in rows}
    if (len(sizes) > 1 or len(timings) != len(rows)
            or sorted(int(row[0]) for row in rows) != list(range(1, len(rows) + 1))
            or (expected is not None and len(rows) > expected)):
        raise ValueError("Inconsistent module sequence, inspect original log")
    samples = {}
    if rows:
        samples["first"] = rows[0][2]
        if len(rows) == expected:
            samples["last"] = rows[-1][2]
        samples["slowest_observed"] = max(timings, key=timings.get)
    failure = re.search(r"CalledProcessError:.*?[/\\' ]([\w.]+)\.lean['\] )]", log)
    if "lean::memory_exception" in log:
        diagnostic = "explicit Lean memory exception"
    elif "Command exited with non-zero" in resources or "CalledProcessError:" in log:
        diagnostic = "nonzero exit, cause unknown"
    elif rows and len(rows) == expected and "PASS statement contracts" in log:
        diagnostic = "module timings and contract marker present"
    else:
        diagnostic = "unknown"
    rss = fields.get("peak_rss_kib")
    # -M limits Lean's allocator. Observed RSS can exceed it. Neither is a bound
    # on total machine usage, so a budget overrun can veto a plan but never clear it.
    estimate = workers * max(limit_mib, math.ceil(rss / 1024)) if rss else None
    over = estimate > available_mib if estimate and available_mib else None
    return {**fields, "diagnostic": diagnostic,
            "failed_module": failure[1] if failure else None,
            "modules_observed": len(rows), "modules_expected": expected,
            "sample_modules": samples,
            "module_seconds": {m: timings.get(m) for m in dict.fromkeys([*samples.values(), *watch])},
            "workers": workers, "compiler_limit_mib": limit_mib, "screen_mib": estimate,
            "available_after_reserve_mib": available_mib, "over_budget": over}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="One attempt with lean-resources.txt and optional lean-replay.log")
    parser.add_argument("--workers", type=int, required=True, help="Concurrent compiler processes")
    parser.add_argument("--limit-mib", type=int, required=True, help="Compiler -M setting")
    parser.add_argument("--available-mib", type=int, help="Worker budget after operating system and other jobs")
    parser.add_argument("--watch", action="append", default=[], help="Previously expensive module (repeatable)")
    args = parser.parse_args()
    timing = args.directory / "lean-resources.txt"
    log = args.directory / "lean-replay.log"
    report = measure(timing.read_text(encoding="utf-8"),
                     log.read_text(encoding="utf-8", errors="replace") if log.exists() else "",
                     workers=args.workers, limit_mib=args.limit_mib,
                     available_mib=args.available_mib, watch=args.watch)
    print(json.dumps(report, indent=2, allow_nan=False))
    if report["over_budget"]:
        raise SystemExit("Worker estimate exceeds available memory")


if __name__ == "__main__":
    main()
