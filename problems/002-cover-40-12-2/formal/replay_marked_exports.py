"""Replay the historical marked exports or an explicitly selected kernel theorem."""
from argparse import ArgumentParser
from hashlib import file_digest
from pathlib import Path
from subprocess import run, DEVNULL
from tempfile import TemporaryDirectory
from time import monotonic
from shutil import which

MODULES = [
    ("FiveResidualContract", "CoverForty.FiveOrbit.eight_residual_designs"),
    ("EightBound", "CoverForty.CoreExtend.doubled_types_le_seven"),
]

def main():
    with TemporaryDirectory() as temp:
        for module, theorem in MODULES:
            archive = Path(temp) / (module + ".ndjson")
            for path in [Path(__file__).with_name(module + ".lean"), Path(which("leanexport")), Path(which("lean4lean"))]:
                with path.open("rb") as stream:
                    print("SHA-256", path, file_digest(stream, "sha256").hexdigest(), flush=True)
            started = monotonic()
            with archive.open("wb") as output:
                run(["leanexport", module, "--", theorem], stdout=output, check=True)
            with archive.open("rb") as stream:
                print(theorem, archive.stat().st_size, "export bytes; SHA-256", file_digest(stream, "sha256").hexdigest(), flush=True)
            run(["lean4lean", "--import", str(archive)], stdin=DEVNULL, check=True)
            print(f"PASS {theorem} in {monotonic()-started:.1f} seconds", flush=True)

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--theorem", nargs=2, action="append", metavar=("MODULE", "NAME"),
                        help="Check this export instead of the historical defaults; repeatable")
    selected = parser.parse_args().theorem
    if selected:
        MODULES = selected
    main()
