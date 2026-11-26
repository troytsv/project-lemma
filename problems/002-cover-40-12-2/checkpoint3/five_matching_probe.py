"""Measure how much triple matching adds to the two remaining exact-five searches."""
from time import process_time

from five_core_packing import solve
from six_boundary_probe import run

CORES = ([170, 212, 263, 537, 1121], [195, 269, 534, 1066, 2097])


def main():
    for core in CORES:
        try:
            solve(core, 10, seconds=8)
        except ValueError as error:
            if not str(error).startswith("feasible packing of masks:"):
                raise
            print("Basic resource control", core, error)
        else:
            raise RuntimeError("expected a resource-feasible low population")
        start = process_time()
        result = run(core, 10, False, False, True, start + 30)
        print("Matching search", core, result["stats"], "survivors", len(result["survivors"]),
              "CPU seconds", round(process_time() - start, 3))
        if result["survivors"]:
            raise RuntimeError("a matching-feasible population survived")


if __name__ == "__main__":
    main()
