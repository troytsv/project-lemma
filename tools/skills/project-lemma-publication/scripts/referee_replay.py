"""Use the existing gate, then audit its compiled paper and linked Statement.lean."""

import argparse
import os
from pathlib import Path

from formal_gate import audit
from referee import audit_modules, check_contract_file, module_sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("lean", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    try:
        inventory = args.inventory.resolve()
        audit(inventory, args.lean)
        if inventory.name != "theorem-contracts.json":
            return
        problem = inventory.parent.parent
        build_dir = Path(os.environ["LEAN_PATH"].split(os.pathsep)[0]).resolve()
        sources = module_sources(problem)
        built = {".".join(path.relative_to(build_dir).with_suffix("").parts)
                 for path in build_dir.rglob("*.olean")}
        if built != sources.keys():
            raise ValueError(f"compiled/source module coverage mismatch: {sorted(built ^ sources.keys())}")
        audit_modules(sources, args.lean, build_dir=build_dir)
        check_contract_file(problem, args.lean)
    except (KeyError, ValueError, OSError) as error:
        parser.exit(1, f"Clean proof/referee replay failed: {error}\n")


if __name__ == "__main__":
    main()
