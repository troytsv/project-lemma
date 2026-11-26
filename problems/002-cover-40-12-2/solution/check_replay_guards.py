"""Regression controls for integer splits and empty marked-search selections."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "checkpoint2")]
from verify_extensions import verify as verify_extension
from verify_plane import verify as verify_plane


def reject(action, label):
    try:
        action()
    except ValueError:
        return
    raise AssertionError(f"accepted {label}")


def find_split(node):
    if isinstance(node, list) and node:
        if node[0] == "integer":
            return node
        for child in node:
            split = find_split(child)
            if split is not None:
                return split
    return None


def check():
    plane = json.loads((ROOT / "search/plane-certificate.json").read_bytes())
    with tempfile.TemporaryDirectory() as temp:
        destination = Path(temp) / "mutated-plane.json"
        for bound in (1.01, True):
            mutant = deepcopy(plane)
            split = find_split(mutant["cases"]["1279"])
            if split is None or split[2] != 1:
                raise AssertionError("missing known plane split")
            split[2] = bound
            destination.write_text(json.dumps(mutant), encoding="utf-8")
            reject(lambda: verify_plane(destination), f"plane split at {bound!r}")

    extension = json.loads((ROOT / "checkpoint2/extension/ten.json").read_bytes())[0]
    dual = extension["proof"][1]
    extension["proof"] = ["pack", ["branch", 0, 1, dual, dual]]
    verify_extension(extension, False)
    for position, value in ((2, 1.01), (2, True), (1, False)):
        mutant = deepcopy(extension)
        mutant["proof"][1][position] = value
        reject(lambda: verify_extension(mutant, False), f"extension split with {value!r}")

    command = ["node", str(ROOT / "checkpoint4/check_layers.mjs"), "20"]
    for arguments, message in (
        (["0", "--low-only", "--d=6"], "invalid number of marked doubles"),
        (["99", "--low-only"], "no four-core cases selected"),
        (["99", "--low-only", "--d=3"], "no marked cases selected"),
        (["99", "--low-only", "--two-catalogue"], "no two-core cases selected"),
    ):
        result = subprocess.run(command + arguments, capture_output=True, text=True)
        if result.returncode == 0 or message not in result.stderr:
            raise AssertionError(f"expected a selector error for {arguments}: {result}")
    print("Fractional and Boolean split mutations and empty search selectors rejected.")


if __name__ == "__main__":
    check()
