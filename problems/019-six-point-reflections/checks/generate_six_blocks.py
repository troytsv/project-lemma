"""Generate the kernel-checked blocks for the six-point line extensions."""
from argparse import ArgumentParser
from pathlib import Path
import re


BLOCK_SIZE = 12
BLOCK_COUNT = 12


def generate(formal):
    """The aggregate proof checks that the block union is the literal five-point catalogue."""
    names = []
    source = (formal / "FiveData.lean").read_text(encoding="utf-8")
    bases = re.findall(r"^  (\[[0-9, ]+\])", source, re.MULTILINE)
    if len(bases) != BLOCK_COUNT * BLOCK_SIZE:
        raise ValueError("Unexpected five-point catalogue size")
    chunks = []
    lemmas = []
    for i in range(BLOCK_COUNT):
        name = f"SixBlock{i + 1:02d}"
        chunk = f"((fiveCatalogue.drop {BLOCK_SIZE * i}).take {BLOCK_SIZE})"
        lemma = f"checked{i + 1:02d}"
        start = i * BLOCK_SIZE
        rows = bases[start:start + BLOCK_SIZE]
        cases = [f"base{j:03d}" for j in range(start, start + len(rows))]
        proofs = "\n\n".join(
            f"private theorem {case} : checkBase {row} = true := by decide +kernel"
            for case, row in zip(cases, rows)
        )
        (formal / f"{name}.lean").write_text(
            "import SixExtension\nimport FiveData\n\nnamespace Reflection019.Extension\n\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\n"
            + proofs + "\n\n"
            + f"theorem {lemma} : {chunk}.all checkBase = true := by\n"
            f"  change [{', '.join(rows)}].all checkBase = true\n"
            f"  simp only [List.all_cons, List.all_nil, {', '.join(cases)}, Bool.true_and]\n\n"
            "end Reflection019.Extension\n", encoding="utf-8")
        names.append(name)
        chunks.append(chunk)
        lemmas.append(lemma)

    imports = "\n".join("import " + n for n in names)
    flattened = " ++\n      ".join(chunks)
    (formal / "SixCatalogue.lean").write_text(
        imports + "\n\nnamespace Reflection019.Extension\n\n"
        "theorem catalogue_checked {b : List ℤ} (h : b ∈ fiveCatalogue) : checkBase b = true := by\n"
        "  have allChecked : fiveCatalogue.all checkBase = true := by\n"
        f"    change ({flattened}).all checkBase = true\n"
        "    simp only [List.all_append, " + ", ".join(lemmas) + ", Bool.true_and]\n"
        "  exact List.all_eq_true.mp allChecked _ h\n\nend Reflection019.Extension\n",
        encoding="utf-8")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("formal", type=Path)
    generate(parser.parse_args().formal)
