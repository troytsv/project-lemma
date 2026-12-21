"""Compare the compiled star search with every low frontier of the price proof."""
from collections import defaultdict, Counter
import subprocess, json, time, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from centres import starters
from rows import identity, iso
from verify import check_low, require
H = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2 or not __debug__:
    raise SystemExit("Use python3 -B cross.py PATH_TO_EXECUTABLE with assertions enabled")
groups = defaultdict(list)
cases = [json.loads(r) for r in (H / 'prices.jsonl').read_text().splitlines()]
for i, (f, M, _, _) in enumerate(cases):
    k, a = identity(M, f)
    groups[f, k].append((i, tuple(M), a))
S = list(starters())
require(Counter(len(r) for _, r in S) == {4:11, 5:18, 6:23, 7:4}, 'starter count')
stdin = ''.join(' '.join(map(str, [i, key, len(r), *r])) + '\n' for i, (key, r) in enumerate(S))
print('centres', Counter(len(r) for _, r in S))
start = time.monotonic()
out = subprocess.run([str(Path(sys.argv[1]).resolve()), '0', str(len(S) - 1), '1000000', 'emit'], input=stdin, text=True,
                   capture_output=True, timeout=60, check=True)
print('separate search elapsed seconds', round(time.monotonic() - start, 3))
hits = Counter()
summary = []
levels = Counter()
for line in out.stdout.splitlines():
    if line.startswith('q '):
        print(line)
        _, n, s, t = line.split()
        summary.append((int(n), int(s.split('=')[1]), int(t.split('=')[1])))
    if not line.startswith('LOW '):
        continue
    masks = list(map(int, line.split()[1:]))
    n = len(masks)
    levels[n] += 1
    columns = tuple(sorted(sum(1 << j for j, m in enumerate(masks) if m >> i & 1) for i in range(15)))
    check_low(columns, n)
    key, a = identity(columns, n)
    match = [i for i, r, b in groups[n, key] if iso(columns, r, a, b)]
    require(len(match) == 1, 'ambiguous or absent equivalence')
    hits[match[0]] += 1
require(levels == {10:4548, 11:1009, 12:129, 13:2}, 'layout counts')
require([(n, s) for n, s, _ in summary] == [(i, levels[i]) for i in range(10, 16)]
        and sum(t for _, _, t in summary) == 152529, 'completion inventory')
require(len(cases) == 568, 'price inventory')
require(set(hits) == set(range(len(cases))), 'missing low systems in star search')
print('all', sum(hits.values()), 'layouts map onto', len(hits), 'exact classes')
