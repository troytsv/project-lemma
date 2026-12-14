"""Compare the classifier with its rows in the extended Lean matrices."""
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "30fb86997c42595e33ae6865a5f9e52a8ad95ba21cfa1b6bca1023a8721b0a3e"


def select(expression, numbers):
    # Parse the generated (if j < n then ... else ...) expressions.
    # Leaves can be reused. Their names need not be the stage numbers.
    tokens = iter(expression.replace("(", " ( ").replace(")", " ) ").split())

    def tree():
        token = next(tokens)
        if token != "(":
            return [numbers[token]] * 41
        assert [next(tokens) for _ in range(3)] == ["if", "j", "<"]
        n = int(next(tokens))
        assert next(tokens) == "then"
        left = tree()
        assert next(tokens) == "else"
        right = tree()
        assert next(tokens) == ")"
        return left[:n] + right[n:]

    result = tree()
    assert next(tokens, None) is None
    return result


def compare(source, tables):
    numbers = {}
    matrices = {}
    for line in source.splitlines():
        if line.startswith("def B"):
            name, body = line[4:].split(" := ")
            key = name.split()[0]
            if name == key + " : Nat":
                numbers[key] = int(body, 16)
            else:
                assert name == key + " (j : Nat) : Nat"
                matrices[key] = select(body, numbers)

    fields = 0
    assert len(tables) == 10
    for k, stages in enumerate(tables, 1):
        assert len(stages) == 41
        for j, rows in enumerate(stages):
            packed = matrices[f"B{k:02}"][j]
            for u, row in enumerate(rows):
                assert len(row) == 4
                for h, value in enumerate(row):
                    actual = (packed >> (16 * (4 * u + h))) & 65535
                    assert value == actual, (k, j, u, h, value, actual)
                    fields += 1
    assert fields == 114092
    return fields


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    raw = (HERE / "certificate.gz").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    tables = [json.loads(line) for line in gzip.decompress(raw).splitlines()]
    source = (HERE.parent / "formal" / "Tables.lean").read_text("utf-8")
    print(compare(source, tables), "classifier entries match Tables.lean")
