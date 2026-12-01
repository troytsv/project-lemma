#!/usr/bin/env bash
set -euo pipefail

sample() {
  while true; do
    date -u
    df -BM "$RUNNER_TEMP"
    df -i "$RUNNER_TEMP"
    awk '/^(MemTotal|MemAvailable|SwapTotal|SwapFree):/' /proc/meminfo
    cg=$(sed -n 's/^0:://p' /proc/self/cgroup)
    for root in /sys/fs/cgroup "/sys/fs/cgroup$cg"; do
      for metric in memory.current memory.peak memory.max memory.events memory.swap.current memory.swap.peak memory.swap.max memory.swap.events; do
        if [[ -r "$root/$metric" ]]; then
          printf '%s: ' "$root/$metric"
          paste -sd ' ' "$root/$metric"
        fi
      done
    done
    awk '/^(pgmajfault|pswpin|pswpout) / {print}' /proc/vmstat
    ps -eo pid,ppid,comm,rss,etimes,time,pcpu,args --sort=-rss | awk 'NR==1 || $3=="lean"'
    sleep 15
  done
}

sample &
monitor=$!
trap 'kill "$monitor" 2>/dev/null || true; wait "$monitor" 2>/dev/null || true' EXIT
lake env python3 -B "$GITHUB_WORKSPACE/ci/.github/problem-002/rebuild.py" "$GITHUB_WORKSPACE" \
  "$RELEASE_SHA" "$@"
