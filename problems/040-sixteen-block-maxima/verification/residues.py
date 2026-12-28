"""Check the first population above the proposed maximum on all 27 progressions."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from people import BOUNDARIES, ordinary


BELOW = [(3, 10), (8, 27), (12, 41), (19, 65), (24, 82), (40, 137)]
AT = [(7, 24), (14, 48), (35, 120)]


def charges(k, v):
    assert v <= 4 * k
    a, rem = divmod(4 * k - v, 3)
    g = 7 * v - 24 * k
    p = 5 * v - 15 * k - 12 * a
    q = 4 * v - 13 * k - 4 * a
    assert 3 * q == p + g
    return a, rem, g, p, q


def increments():
    at, below, rows = [], [], []
    for base in range(3, 30):
        entry = ordinary(base) + 1
        a, t, g, p, q = charges(base, entry)
        # Adding (27,93) raises 4k-v by 15. The same remainders and
        # increments therefore recur at every step of the ordinary rule.
        assert p > 0 and ordinary(base + 27) + 1 == entry + 93
        assert charges(base + 27, entry + 93) == (a + 5, t, g + 3, p, q + 1)
        last = (-g) // 3
        assert g + 3 * (last + 1) > 0
        for i in range(last + 1):
            k, v = base + 27 * i, entry + 93 * i
            if k == 13:
                continue
            assert v == ordinary(k) + 1
            margins = charges(k, v)
            assert margins == (a + 5 * i, t, g + 3 * i, p, q + i)
            assert margins[2] <= 0
            if margins[2] == 0:
                assert k % 21 != 0 and margins[4] > 0
                at.append((k, v))
            else:
                below.append((k, v))
        rows.append([base, entry, a, t, g, p, q, last])
    assert len(rows) == 27 and sorted(at) == AT and sorted(below) == BELOW
    assert charges(13, 45)[2:] == (3, 6, 3)
    assert charges(13, 44)[2] == -4 and 44 + 93 == 137 and (40, 137) in below
    assert charges(40, 137)[-1] == 0
    assert 12 * 82 == 41 * 24 and 12 * 41 == 41 * 12
    assert [2 * t for t in (12, 41)] == [24, 82]
    assert 7 * 72 == 24 * 21 and BOUNDARIES[21] == 72 and (21, 72) not in at
    assert all(n == (44 if k == 13 else ordinary(k)) for k, n in BOUNDARIES.items())
    return dict(below=BELOW, at=AT, residue_rows=rows, one_off=[13, 45], ordinary_only=[13, 44],
                equality_price=[40, 137], duplication=[[12, 41], [24, 82]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    observed = increments()
    assert json.loads(json.dumps(observed)) == json.loads((HERE / "residues.json").read_bytes())
    print("PASS 27 progressions, first forbidden populations with 7v = 24k", AT)
    print("PASS first forbidden populations with 7v < 24k", BELOW)
