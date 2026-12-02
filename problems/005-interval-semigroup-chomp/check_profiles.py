"""Replay compact outcome profiles using physical boards and semigroup deletions."""
import argparse
import base64
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import platform
from time import perf_counter, process_time


DATA = Path(__file__).resolve().parent / "data"


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(raw):
    start = process_time()
    wall = perf_counter()
    data = json.loads(raw)
    a, k, last, g = (data[key] for key in ("a", "k", "last", "g"))
    maximum = max(last + g, g + a)
    present = {0}
    for point in range(maximum + 1):
        if point in present:
            present.update(point+n for n in range(a, a+k+1) if point+n <= maximum)
    gaps = sorted(set(range(maximum+1)) - present)
    require(gaps == data["gaps"] and gaps[-1] == g, "incorrect gap set")
    require(all(g+i in present for i in range(1,a+1)), "incomplete conductor check")
    positive = sorted(present - {0})
    keep = {m: ~sum(1<<y for y in positive if y-m in present) for m in positive}
    universe = sum(1<<y for y in positive)
    available_ideals = {}
    recent = deque()
    values = {}
    prefix = 0
    entries = transitions = 0
    opening = None
    vectors = {}
    for x in positive:
        if x > last:
            break
        # Every move y < x-g leaves the full board after opening y. Its outcome
        # was checked at row y. Enumeration stops immediately at a losing opening.
        while recent and recent[0][0] < x-g:
            _, boards = recent.popleft()
            for board in boards:
                del values[board]
        permitted = tuple(d for d in gaps if x+d in present)
        expected_mask = sum(1 << i for i, d in enumerate(gaps) if x+d in present)
        require(expected_mask == int(data["rows"][x]["present"]), f"availability mask differs at {x}")
        if permitted not in available_ideals:
            ideals = [0]
            for d in permitted:
                lower = sum(1<<p for p in permitted if p < d and d-p in present)
                ideals += [v | (1<<d) for v in ideals if v & lower == lower]
            available_ideals[permitted] = ideals
        ideals = available_ideals[permitted]
        row = bytearray()
        boards = []
        near = ~((1<<max(x-g,0))-1)
        for ideal in ideals:
            board = prefix | (ideal << x)
            require(board not in values, "duplicate least-missing representation")
            live = board & near
            wins = False
            while live:
                bit = live & -live
                live ^= bit
                target = board & keep[bit.bit_length()-1]
                transitions += 1
                if not values[target]:
                    wins = True
                    break
            row.append(wins)
            values[board] = wins
            boards.append(board)
        require(boards[-1] == universe & keep[x], "maximal board differs from opening")
        require(row == base64.b64decode(data["rows"][x]["outcomes"],validate=True),
                f"minimax row differs at {x}")
        entries += len(row)
        vectors[x] = bytes(row)
        if not row[-1]:
            opening = x
            require(x == last, "unexpected winning opening before final row")
        recent.append((x, boards))
        prefix |= 1<<x
    require(opening == data["early"], "opening mismatch")
    repeat = data["repeat"]
    if opening is None:
        first, second, width = repeat
        require(g < first < second and width == g and second+g-1 == last,
                "invalid window endpoints")
        for x in range(first, first+g):
            require(vectors[x] == vectors[x+second-first], "different window rows")
    else:
        require(repeat is None, "unexpected window for a first-player win")
    return dict(a=a,k=k,winning_opening=opening,repeat=repeat,entries=entries,
                minimax_transitions=transitions,cpu_seconds=round(process_time()-start,3),
                wall_seconds=round(perf_counter()-wall,3),
                sha256=hashlib.sha256(raw).hexdigest())


def checked_input(case):
    encoded = (DATA / case["name"]).read_bytes()
    require(hashlib.sha256(encoded).hexdigest() == case["gzip_sha256"], "gzip digest mismatch")
    raw = gzip.decompress(encoded)
    require(len(raw) == case["raw_bytes"] and hashlib.sha256(raw).hexdigest() == case["raw_sha256"],
            "original input digest mismatch")
    return raw


def controls(raw):
    changed = json.loads(raw)
    last = changed["last"]
    outcomes = bytearray(base64.b64decode(changed["rows"][last]["outcomes"]))
    outcomes[-1] ^= 1
    changed["rows"][last]["outcomes"] = base64.b64encode(outcomes).decode()
    displaced = json.loads(raw)
    displaced["repeat"][0] += 1
    results = []
    for name, trial, message in (
        ("last-opening-label", changed, f"minimax row differs at {last}"),
        ("left-window-start", displaced, "different window rows"),
    ):
        start = process_time()
        try:
            verify(json.dumps(trial).encode())
        except ValueError as error:
            require(str(error) == message, f"control {name} failed for an unexpected reason: {error}")
            results.append({"control": name, "status": "rejected", "diagnostic": str(error),
                            "cpu_seconds": round(process_time()-start,3)})
        else:
            raise ValueError(f"invalid control was accepted: {name}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="write exact counts and controls as JSON")
    args = parser.parse_args()
    manifest_path = DATA / "manifest.json"
    cases = json.loads(manifest_path.read_bytes())
    require(len(cases) == 22 and len({(case["a"], case["k"]) for case in cases}) == 22,
            "expected 22 distinct data records")
    runs = []
    for case in cases:
        result = verify(checked_input(case))
        for key in ("a", "k", "winning_opening", "repeat", "minimax_transitions"):
            require(result[key] == case[key], f"{case['name']}: unexpected {key}")
        require(result["entries"] == case["ideal_states"], f"{case['name']}: unexpected state count")
        runs.append(result)
        print(json.dumps(result), flush=True)
    control, = [case for case in cases if (case["a"], case["k"]) == (9, 5)]
    failures = controls(checked_input(control))
    receipt = {
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "python": platform.python_version(), "platform": platform.system(),
        "cases": runs, "negative_controls": failures,
        "total": {
            "cases": len(runs), "alice": sum(r["winning_opening"] is not None for r in runs),
            "bob": sum(r["repeat"] is not None for r in runs),
            "ideal_states": sum(r["entries"] for r in runs),
            "transition_checks": sum(r["minimax_transitions"] for r in runs),
            "minimax_cpu_seconds": round(sum(r["cpu_seconds"] for r in runs), 3),
            "minimax_wall_seconds": round(sum(r["wall_seconds"] for r in runs), 3),
        },
    }
    print(json.dumps({"total": receipt["total"], "controls": failures}))
    if args.receipt is not None:
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
