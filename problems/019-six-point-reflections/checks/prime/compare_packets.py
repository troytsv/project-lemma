"""Compare every covered affine class and its audit fields across the two methods."""

import hashlib
import json
import sys
from collections import Counter
from pathlib import Path


def read(path):
    raw = path.read_bytes()
    return json.loads(raw.decode('utf-8-sig')), hashlib.sha256(raw).hexdigest()


def entries(sequence, is_independent):
    index = {}
    for entry in sequence:
        if is_independent:
            key = tuple(entry['key'])
            r, s, mass = entry['reflectionSize'], entry['stabilizer'], entry['mass']
        else:
            key = tuple(entry['set'])
            r, s, mass = entry['r'], entry['stabilizer'], entry['size']
        if r <= 26:
            assert key not in index, ('duplicate orbit', key)
            index[key] = (r, s, mass)
    return index


def difference(left, right):
    return [dict(key=key, direct=left.get(key), deletion=right.get(key))
            for key in sorted(left.keys() | right.keys()) if left.get(key) != right.get(key)]


def main():
    directory = Path(__file__).resolve().parent
    independent_path = Path(sys.argv[1]) if len(sys.argv) > 1 else directory / 'all-primes.json'
    reference_path = Path(sys.argv[2]) if len(sys.argv) > 2 else directory.parent / 'inventory.json'
    independent, independent_sha = read(independent_path)
    reference, reference_sha = read(reference_path)
    assert independent['cutoff'] == 26
    left_rows = independent['rows']
    right_rows = reference['primes']
    assert [r['p'] for r in left_rows] == [r['p'] for r in right_rows]
    summary, differences = [], []
    for direct, deletion in zip(left_rows, right_rows):
        p = direct['p']
        all_direct = entries(direct['orbits'], True)
        all_deletion = entries(deletion['packet'], False)
        via_deletion = entries(deletion['viaDeletion'], False)
        winners_direct = entries(direct['equality'], True)
        winners_deletion = entries(deletion['winners'], False)
        for label, a, b in [('packet', all_direct, all_deletion),
                            ('viaDeletion', all_direct, via_deletion),
                            ('winners', winners_direct, winners_deletion)]:
            mismatches = difference(a, b)
            if mismatches:
                differences.append(dict(p=p, field=label, mismatches=mismatches))
        if direct['minimum'] != deletion['minimum']:
            differences.append(dict(p=p, field='minimum', direct=direct['minimum'], deletion=deletion['minimum']))
        for r, s, mass in all_direct.values():
            assert mass * s == p * (p - 1) and 30 % s == 0
        orbit_hist = Counter(r for r, _, _ in all_direct.values())
        mass_hist = Counter()
        for r, _, mass in all_direct.values():
            mass_hist[r] += mass
        for r in range(1, 27):
            observed = deletion['orbitHistogram'].get(str(r), {'orbits': 0, 'physical': 0})
            expected = {'orbits': orbit_hist[r], 'physical': mass_hist[r]}
            if expected != observed:
                differences.append(dict(p=p, field='histogram', size=r, direct=expected, deletion=observed))
        summary.append(dict(p=p, minimum=direct['minimum'], comparedOrbits=len(all_direct),
                            comparedPhysicalSets=mass_hist.total(), winners=len(winners_direct),
                            equalityMass=sum(m for _, _, m in winners_direct.values())))
    result = {'independentSha256': independent_sha, 'referenceSha256': reference_sha,
              'primeCount': len(summary), 'matched': not differences,
              'comparedOrbits': sum(r['comparedOrbits'] for r in summary),
              'comparedPhysicalSets': sum(r['comparedPhysicalSets'] for r in summary),
              'comparedWinners': sum(r['winners'] for r in summary),
              'comparedEqualityPhysicalSets': sum(r['equalityMass'] for r in summary),
              'differences': differences, 'primes': summary}
    print(json.dumps(result, indent=2))
    return bool(differences)


if __name__ == '__main__':
    sys.exit(main())
