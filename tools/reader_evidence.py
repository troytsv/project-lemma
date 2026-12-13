"""Reuse the recorded 019 proof only for the identified editorial update."""
import hashlib
import json
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
BASE = "269168e08d9992a73aa2a8709a1f97c88293e2f5"
RUN = "https://github.com/troytsv/project-lemma/actions/runs/49032624056/attempts/1"
PAPER = "problems/019-six-point-reflections"
TOOLS = "tools/skills/project-lemma-publication/scripts/"
WORKFLOW = ".github/workflows/six-point-reflections.yml"
PDF = "cfa34a545a4938324ec9006d66bfa5a8e54100fe3e6af126e0ae52ca9def3e1f"


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def lean_steps(raw):
    # Include runner, install, build, audit and upload. Only job routing differs.
    return raw.split(b"\n  lean:\n", 1)[1].split(b"    name: Clean Lean build", 1)[1]


def eligible():
    if 'version: "2.0.2"' not in (ROOT / PAPER / "CITATION.cff").read_text(encoding="utf-8").splitlines():
        return False
    if hashlib.sha256((ROOT / PAPER / "paper/paper.pdf").read_bytes()).hexdigest() != PDF:
        return False
    edition = json.loads((ROOT / "editions/series.json").read_bytes())["six-point-reflections-v2.0.2"]
    if (edition["proof_revision"], edition["primary_url"], edition["contracts"],
            edition["pdf_sha256"]) != (BASE, RUN, 44, PDF):
        raise ValueError("Incorrect proof reference for Paper 019")
    return same_proof()


def same_proof():
    if lean_steps(git("show", BASE + ":" + WORKFLOW)) != lean_steps(git("show", "HEAD:" + WORKFLOW)):
        return False
    changed = git("diff", "--name-only", "--no-renames", "-z", BASE, "HEAD", "--",
                  PAPER, TOOLS + "formal_gate.py", TOOLS + "referee*.py").decode()
    allowed = {PAPER + "/" + x for x in (
        "README.md", "PUBLICATION.md", "CITATION.cff", "paper/BUILD.md", "paper/paper.pdf",
        "paper/paper.tex", "paper/check_paper.py",
        "publication-actions/v2.0.0.github.release/intent.json",
        "publication-actions/v2.0.0.github.release/outcome.json")}
    return set(changed.split("\0")) - {""} <= allowed


if __name__ == "__main__":
    if eligible():
        print("Proof inputs and Lean steps match", BASE, RUN)
        if "GITHUB_OUTPUT" in os.environ:
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
                print("reuse=true", file=output)
    else:
        print("Full Lean replay required")
