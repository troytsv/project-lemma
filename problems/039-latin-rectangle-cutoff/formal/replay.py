"""Verify the Latin cutoff proof. Use --sources, --cache-modules, --preflight, --probe or --output."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

FORMAL = Path(__file__).resolve().parent
PROBLEM = FORMAL.parent
MAP_HASH = "dbfe5cd2cca035559560ed14fae50c88346712e282be07ed1a68dc9f3c09a019"


def read_checked():
    def get(path, expected):
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"not a plain file: {path.name}")
        data = path.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"file changed: {path.name}")
        return data

    if not __debug__ or sys.version_info < (3, 11):
        raise ValueError("run Python 3.11+ without -O")
    data = json.loads(get(FORMAL / "proof-map.json", MAP_HASH))
    # The proof sources, licenses and shared tools have their own digest table.
    for rel, h in data["files"].items():
        get(PROBLEM / rel, h)
    return data


def main(argv=None, *, overlay=None):
    start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="pinned Lean executable")
    parser.add_argument("--packages", type=Path, default=FORMAL / ".lake/packages")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--sources", action="store_true", help="verify proof and test inputs")
    action.add_argument("--cache-modules", action="store_true", help="list direct Mathlib cache targets")
    action.add_argument("--preflight", action="store_true", help="also verify the compiler and libraries")
    action.add_argument("--probe", type=Path, help="load all upstream imports in a new directory")
    action.add_argument("--output", type=Path, help="new work directory outside formal/")
    args = parser.parse_args(argv)
    info = read_checked()
    sys.path.insert(0, str(FORMAL))
    import buildproof as t
    doc, modules = t.inventory()
    import checks
    records, claims = checks.contracts(doc)
    if args.cache_modules:
        print(" ".join(doc["external"]))
        return
    print("PASS 414 modules, 62 direct Mathlib imports, 29 contracts and 83 named alterations", flush=True)
    if args.sources:
        return
    if args.preflight:
        t.upstream(args.lean, args.packages.resolve(), modules, overlay)
        print("PASS compiler and libraries")
        return
    import extra
    if args.probe:
        path = args.probe.resolve()
        packages = args.packages.resolve()
        t.require(not path.is_relative_to(PROBLEM) and not path.is_relative_to(packages),
                  "choose a fresh directory outside the problem and its dependencies")
        extra.early(t, modules, path, args.lean, packages, info["physical"], overlay)
        return
    extra.referee_context({})  # Refuse stale hosted evidence before the first compiler job.
    build = t.Build(args.lean, args.packages, args.output, overlay)
    t.require(not build.out.exists(), "choose an unused output directory")
    build.build()
    checks.finite(build.out, build.env, info["physical"])
    result = checks.audit(build, info)
    t.require((records, claims) == checks.contracts(doc) and read_checked() == info, "checks changed")
    elapsed = round(time.monotonic() - start, 3)
    t.store(build.out / "receipt.json", dict(result, driver=t.digest(Path(__file__)),
                                            inputs=MAP_HASH, elapsed=elapsed))
    print("PASS Latin cutoff replay", t.digest(build.out / "receipt.json"), elapsed, flush=True)


if __name__ == "__main__":
    main()
