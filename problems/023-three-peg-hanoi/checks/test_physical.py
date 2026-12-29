"""Check the physical game graphs, example histories, and generated proof tables."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    for name in ("generate", "replay", "sample", "region", "examples", "history",
                 "switch_test", "switch_prefixes", "deadline"):
        script = Path(__file__).resolve().with_name(name + ".py")
        subprocess.run([sys.executable, "-I", "-X", "utf8", "-B", script], check=True)
    print("All nine physical checks and regenerations passed.")
