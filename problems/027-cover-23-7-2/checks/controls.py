"""Original blocks, independent local enumeration checks and deliberate failures."""
import json, re
from itertools import combinations
from pathlib import Path
from verify import verify_case, require
from rows import bijective, iso, identity

HERE = Path(__file__).resolve().parent
# Daniel Gordon, LJCR 1.2.1, doi:10.5281/zenodo.24119701, CC BY 4.0.


def examples():
    return json.loads((HERE / "blocks.json").read_bytes())


def literal(name):
    text = (HERE.parent / 'formal/Literal.lean').read_text(encoding='utf-8')
    part = text.split("def " + name + " :", 1)[1].split("| _ =>", 1)[0]
    entries = re.findall(r"\| (\d+) => \{([\d,]+)\}", part)
    require([int(i) for i, _ in entries] == list(range(len(entries))), 'index mismatch')
    return [[int(item) + 1 for item in b.split(',')] for _, b in entries]


def missed(v, B):
    return [(i, j) for i in range(1, v + 1) for j in range(1, i) if not any(i in b and j in b for b in B)]


def physical():
    R = examples()
    for n, m in ((22, 13), (23, 16), (24, 17)):
        B = R[f'C({n},7,2)']
        require(len(B) == m and all(len(x) == len(set(x)) == 7 and min(x) >= 1 and max(x) <= n for x in B), 'wrong blocks')
        require(not missed(n, B), 'uncovered pair')
        require(len({tuple(sorted(b)) for b in B}) == m, 'historical duplicate')
        if n in (22, 23):
            require(literal("a" + str(n)) == B, 'block order or indexing')
        print(n, m, n * (n - 1) // 2, 'pairs')
        if n == 22:
            require(not missed(n, B + [[], []]), 'empty blocks')
            require(not missed(n, B + B[:2]), 'duplicate blocks')
    C = R['C(23,7,2)']
    holes = [len(missed(23, C[:i] + C[i + 1:])) for i in range(16)]
    require(min(holes) == 5, 'minimum loss from deleting a block')
    require(set(missed(23, C[:10] + C[11:])) == {(j, 4) for j in (5, 9, 13, 19, 23)}, 'block 11')
    print('one block dropped, misses', holes)
    # Relax precisely one capacity by one.
    altered = C[:10] + [sorted(set(C[10] + C[13]))] + C[11:13] + C[14:]
    require(len(altered) == 15 and sorted(map(len, altered)) == [7] * 14 + [8] and not missed(23, altered), 'one extra incidence')
    require(literal('extra') == [altered[10]] + altered[:10] + altered[11:], 'merged family')
    print('merge 11 and 14', altered[10])


def rejects(f, reason):
    try:
        f()
    except ValueError as e:
        require(str(e) == reason, 'different failure: ' + str(e))
    else:
        raise ValueError('negative control passed: ' + reason)


def tamper():
    T = [json.loads(line) for line in (HERE / 'prices.jsonl').read_text().splitlines()]
    n, M, steps, final = T[0]
    verify_case(n, M, steps, final)
    rejects(lambda: verify_case(n, M, [], [0] * 16), 'nonpositive demand')
    rejects(lambda: verify_case(n, M, [], [1] + [0] * 15), 'positive candidate')
    for n, M, steps, v in T:
        if not steps:
            continue
        rejects(lambda: verify_case(n, M, [], v), 'positive candidate')
        x, p = steps[0]
        rejects(lambda: verify_case(n, M, [(x, [0] * 16)] + steps[1:], v), 'nonpositive demand')
        rejects(lambda: verify_case(n, M, [steps[0]] + steps, v), 'removed candidate unavailable')
        print('conditional control', n, len(steps))
    require(not bijective((0, 1, 2), (0, 1, 1), [0, 0]), 'nonbijection')
    # A collision of the preliminary colors must not merge nonisomorphic layouts.
    from rows import layers
    old = {}
    for size, T in layers():
        if size > 4:
            break
        for m in T:
            key, A = identity(m, size)
            if key in old:
                r, B = old[key]
                if not iso(m, r, A, B):
                    from itertools import permutations
                    require(not any(bijective(m, r, f) for f in permutations(range(size))), 'false discrepancy')
                    print('color collision distinguished', m, r)
                    return
            old[key] = m, A
    raise ValueError('expected a collision')


# Missing high/high hits are real, even at integral loads on every block.
# Each digit is a block index, with a=10,...,e=14. Repeated rows are different points.
BLIND = {
    3:    "4568b 0278b 1368c 1368c 1368c 135ab 135ab 135ab 0279d 0279d 029de 029de 0256e",
    36:   "125ab 125ab 0368c 0368c 068ce 068ce 0456e 1249d 1249d 1249d 1249d 057ab 057ab",
    68:   "1378c 1378c 026ab 026ab 026ab 0134e 0459d 1259d 1259d 078ce 0259d 146ab 178ce",
    471:  "0378c 036ab 06abe 06abe 0478c 0478c 1259d 1259d 1259d 1259d 126ab 01278c",
}


def residual():
    from verify import options
    T = list(map(json.loads, (HERE / 'prices.jsonl').read_text().splitlines()))
    require({i for i, t in enumerate(T) if t[2]} == set(BLIND), 'wrong conditional cases')
    for i, s in BLIND.items():
        f, M, vs, v = T[i]
        H = [frozenset(int(x, 16) for x in w) for w in s.split()]
        slots, P = options(M, f)
        require(len(H) == 23 - f and set(H) <= P, 'invalid high point')
        blocks = [[a + 1 for a in range(f) if M[j] >> a & 1] + [a + f + 1 for a, p in enumerate(H) if j in p]
                for j in range(15)]
        require(all(len(b) == len(set(b)) == 7 for b in blocks), 'invalid loads')
        holes = missed(23, blocks)
        require(len(holes) == {3:28, 36:32, 68:19, 471:27}[i], 'miss count')
        require(holes and min(min(h) for h in holes) > f, 'low miss, or real completion')
        print('omit high/high', i, len(H), 'high rows', len(holes), 'missed pairs')
        if i == 3:
            require(len(holes) == 28 and len(P) == 53, 'worked layout')
            def cost(p, U):
                return len(p & set(U))
            (q, _), (r, _) = vs
            x, y = map(frozenset, (q, r))
            require(x == {0, 2, 7, 9, 13} and y == {0, 2, 7, 8, 11}, 'example removals')
            def spaces(a, U):
                return sum(slots[t] - (t in a) for t in U)
            require(len([p for p in P if x & p]) == 44 and all(cost(p, [7, 9, 14]) >= 1 for p in P if x & p)
                    and spaces(x, [7, 9, 14]) == 8, 'conditional 1')
            require(H[0] == {4, 5, 6, 8, 11} and H[8] == x and not H[0] & x, 'figure disjoint pair')
            require({j for j, w in enumerate(M) if w & 1} == {0, 4, 10, 12}, 'figure low')
            P.remove(x)
            require(len([p for p in P if y & p]) == 41 and
                    all(cost(p, [7, 8, 11]) + 3 * (14 in p) >= 1 + 2 * (0 in p) for p in P if y & p)
                    and spaces(y, [7, 8, 11]) + 3 * spaces(y, [14]) == 19 and 12 + 2 * spaces(y, [0]) == 22, 'conditional 2')
            P.remove(y)
            require(len(P) == 51 and all(cost(p, [4, 10, 12, 14]) >= 1 for p in P)
                    and spaces([], [4, 10, 12, 14]) == 10, 'terminal 3')
    n, m, _, _ = T[0]
    b, P = options(m, n)
    require(len(P) == 15 and [b[i] for i in (4, 7, 10, 14)] == [1, 4, 2, 2] and
            all(p & {4, 7, 10, 14} for p in P), 'worked first case')


if __name__ == '__main__':
    physical()
    residual()
    tamper()
