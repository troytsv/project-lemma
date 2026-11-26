"""Run a bounded low-row probe on the two- and three-double marked layouts."""
import argparse
import json
from time import process_time

from four_packing_probe import search

# PublicationSpec.fiveRowLayouts, whose equality with eightReps is checked in Lean.
LAYOUTS = (
    (15,113,897,1170,7169), (15,1170,113,897,7169),
    (170,212,263,537,1121), (170,263,212,537,1121), (263,537,170,212,1121),
    (195,269,534,1066,2097), (269,534,195,1066,2097), (269,2097,195,534,1066),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=2, help="CPU budget per layout")
    args = parser.parse_args()
    if not 0 < args.seconds <= 30:
        parser.error("choose a per-layout budget in (0,30] seconds")
    for d in (2, 3):
        for index, row in enumerate(LAYOUTS, 1):
            core, marked = (row[:2], row[2:]) if d == 2 else (row[2:], row[:2])
            start = process_time()
            result = search(core, start + args.seconds, False, True, True, marked)
            print(json.dumps(dict(doubles=d, layout=index, **result, cpu=process_time()-start)), flush=True)


if __name__ == "__main__":
    main()
