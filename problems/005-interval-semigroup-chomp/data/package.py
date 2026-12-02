"""Build byte-preserving gzip inputs for the independent Problem 005 replay."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import re


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("recorded_audit", type=Path)
    args = parser.parse_args()
    target = Path(__file__).resolve().parent
    expected = json.loads(args.recorded_audit.read_bytes())
    if len(expected) != 22 or len({(v["a"], v["k"]) for v in expected}) != 22:
        raise ValueError("expected exactly 22 distinct audited Table 1 inputs")
    manifest = []
    for case in expected:
        a, k = case["a"], case["k"]
        stem = "wide" if (a, k) == (13, 3) else "ideal"
        source = args.archive / f"{stem}-case-{a}-{k}.json"
        raw = source.read_bytes()
        raw_hash = hashlib.sha256(raw).hexdigest()
        if raw_hash != case["sha256"]:
            raise ValueError(f"original input digest mismatch: {source.name}")
        data = json.loads(raw)
        if (data["a"], data["k"], data["early"], data["repeat"]) != (
            a, k, case["winning_opening"], case["repeat"]
        ):
            raise ValueError(f"original input scope mismatch: {source.name}")
        # Original headers hold only numeric metadata and the compact bitset data.
        numeric = {"a", "allIdealCount", "bound", "cpu_us", "early", "evalCount", "g", "k", "last", "size"}
        if (set(data) != numeric | {"budget", "gaps", "repeat", "rows"}
                or any(data[key] is not None and type(data[key]) is not int for key in numeric)
                or type(data["budget"]) is not bool
                or any(type(value) is not int for value in data["gaps"])
                or data["repeat"] is not None and any(type(value) is not int for value in data["repeat"])
                or any(row is not None and (
                    set(row) != {"outcomes", "present"}
                    or not re.fullmatch(r"[A-Za-z0-9+/]+=*", row["outcomes"])
                    or not str(row["present"]).isdecimal()
                ) for row in data["rows"])):
            raise ValueError(f"unexpected heading keys in {source.name}: {sorted(data)}")
        stored = io.BytesIO()
        with gzip.GzipFile(fileobj=stored, mode="wb", filename="", mtime=0, compresslevel=9) as output:
            output.write(raw)
        compressed = stored.getvalue()
        if gzip.decompress(compressed) != raw:
            raise ValueError(f"gzip roundtrip failed: {source.name}")
        name = f"case-{a}-{k}.json.gz"
        (target / name).write_bytes(compressed)
        manifest.append({
            "a": a, "k": k, "name": name, "original_name": source.name,
            "raw_sha256": raw_hash, "gzip_sha256": hashlib.sha256(compressed).hexdigest(),
            "raw_bytes": len(raw), "gzip_bytes": len(compressed), "last_row": data["last"],
            "winning_opening": data["early"], "repeat": data["repeat"],
            "ideal_states": case["entries"], "minimax_transitions": case["minimax_transitions"],
        })
    (target / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Packed {len(manifest)} original inputs, "
          f"{sum(v['raw_bytes'] for v in manifest):,} raw to "
          f"{sum(v['gzip_bytes'] for v in manifest):,} gzip bytes")


if __name__ == "__main__":
    main()
