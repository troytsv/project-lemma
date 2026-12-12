"""Recompute the finite prime packets, independent search, and physical equality counts."""
import shutil

import physical
import regenerate


def main():
    if not shutil.which("node"):
        raise SystemExit("The independent direct search requires Node.js.")
    regenerate.main()
    physical.main()
    print("The altered orbit mass was rejected.")


if __name__ == "__main__":
    main()
