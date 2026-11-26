"""Recreate the first four-double marking's mask-54 CNF and replay its RUP proof."""

from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import subprocess
from tempfile import TemporaryDirectory

from check_sample_pair_controls import fits
from replay_rup import verify
from two_core_sat import FIXED
from two_core_shared_loads import encoding


def run(solver):
    required = 54
    ids, cnf = encoding(True, (required,))
    rows = (*FIXED, required)
    allowed = []
    for row, variable in ids.items():
        if fits(rows, FIXED[:4], (row,)):
            allowed.append(row)
        else:
            cnf.clause(-variable)
    for a, b in combinations(allowed, 2):
        if not fits(rows, FIXED[:4], (a, b)):
            cnf.clause(-ids[a], -ids[b])
    for cut in (46,58,106,172,178,180,202,204,210,387,424,464,649,674,708,1162,
                1172,1185,338,588,1076):
        if cut in ids:
            cnf.clause(-ids[cut])
    with TemporaryDirectory() as tmp:
        source, proof = (Path(tmp) / name for name in ("root54.cnf", "root54.lrat"))
        cnf.write(source)
        digest = sha256(source.read_bytes()).hexdigest()
        if digest != "8f96f15eff8aaec0a6f0c3f04d2ee2607aa038d0d8fb58de5ce0a1bfb30d5192":
            raise ValueError("CNF differs from the screened specimen")
        result = subprocess.run([str(solver), "-q", "--lrat", "--no-binary", source, proof],
                                capture_output=True, timeout=30)
        if result.returncode != 20:
            raise RuntimeError(f"solver exit {result.returncode}")
        last = verify(source, proof)
        data = proof.read_bytes()
        print(f"Replayed mask 54: {len(cnf.clauses)} clauses, {len(data)} proof bytes, final clause {last}.")
        # Keep all the preceding valid inferences, then omit the final conflict hint.
        lines = data.splitlines()
        final = lines[-1].split()
        if final[1] != b"0" or len(final) < 4:
            raise ValueError("expected a terminal empty-clause inference")
        proof.write_bytes(b"\n".join([*lines[:-1], b" ".join([*final[:-2], b"0"])])+b"\n")
        try:
            verify(source, proof)
        except ValueError as error:
            if "missing terminal conflict" not in str(error):
                raise
        else:
            raise AssertionError("checker accepted a corrupted proof")
        print("Corrupted final conflict rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    run(parser.parse_args().solver.resolve())
