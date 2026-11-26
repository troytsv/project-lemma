"""Check the addition, deletion and reverse-unit-propagation fragment of text LRAT."""

from pathlib import Path
import argparse


def verify(cnf, proof):
    clauses = {}
    with Path(cnf).open(encoding="ascii") as stream:
        header = stream.readline().split()
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise ValueError("expected a DIMACS CNF header")
        variables, count = map(int, header[2:])
        for i, line in enumerate(stream, 1):
            row = list(map(int, line.split()))
            if not row or row[-1] != 0 or any(not 0 < abs(v) <= variables for v in row[:-1]):
                raise ValueError(f"invalid input clause {i}")
            clauses[i] = tuple(dict.fromkeys(row[:-1]))
    if len(clauses) != count:
        raise ValueError("input clause count differs from header")
    last = count
    derived_empty = False
    with Path(proof).open(encoding="ascii") as stream:
        for line_no, line in enumerate(stream, 1):
            parts = line.split()
            if len(parts) < 3 or parts[-1] != "0":
                raise ValueError(f"malformed LRAT line {line_no}")
            number = int(parts[0])
            if parts[1] == "d":
                for i in map(int, parts[2:-1]):
                    del clauses[i]
                continue
            if number <= last:
                raise ValueError(f"nonincreasing addition identifier at {line_no}")
            sep = parts.index("0", 1)
            row = tuple(map(int, parts[1:sep]))
            hints = list(map(int, parts[sep+1:-1]))
            if any(i <= 0 for i in hints):
                raise ValueError("RAT hints are outside this checker's RUP fragment")
            if any(not 0 < abs(v) <= variables for v in row):
                raise ValueError("derived literal outside declared range")
            assigned = {-v for v in row}
            conflict = any(-v in assigned for v in assigned)
            for i in hints:
                clause = clauses[i]
                if conflict or any(v in assigned for v in clause):
                    raise ValueError(f"redundant or satisfied hint {i} at {line_no}")
                live = {v for v in clause if -v not in assigned}
                if not live:
                    conflict = True
                elif len(live) == 1:
                    assigned.update(live)
                else:
                    raise ValueError(f"hint {i} was not unit at {line_no}")
            if not conflict:
                raise ValueError(f"missing terminal conflict on line {line_no}")
            clauses[number] = row
            last = number
            derived_empty |= not row
    if not derived_empty:
        raise ValueError("certificate never derived the empty clause")
    return last


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    print(f"Verified derivation of the empty clause; final addition {verify(args.cnf, args.proof)}.")
