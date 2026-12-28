"""Check actual pairs of people directly. This script requires only Python 3.11+."""
from pathlib import Path
from sys import path
import json

HERE = Path(__file__).resolve().parent
path.insert(0, str(HERE))
from people import BOUNDARIES, ordinary, require, verify


def main():
    result = verify(HERE.parent / "formal/C16Data.lean")
    reference = json.loads((HERE / "people.json").read_bytes())
    require(dict(json.loads(json.dumps(result)), anchors=[list(p) for p in BOUNDARIES.items()],
                 formula_exception=[13, ordinary(13), 44]) == reference, "changed pair checks")
    require(ordinary(13) == 43 and ordinary(40) == 136, "exception was repeated")
    v = result["adverse_controls"]
    print("PASS 27 ordinary seeds with zero, one and two packets, plus the 44-person cover")
    print("PASS indexed and full blocks, repeated slots, shifted labels and distinct people with equal masks")
    print("PASS invalid append to 137 misses", v["naive_append_missing"], "pairs including (0, 93)")


if __name__ == "__main__":
    main()
