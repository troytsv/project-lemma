"""Conventional local SAT pilot for one marked exact-four geometry."""

import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter


FIXED = (212, 263, 537, 1121, 170)
MULTIPLICITY = (2, 2, 2, 2, 1)
COLUMNS = tuple(1 << j for j in range(15))


def excess(a, b):
    return (a & b).bit_count() - 1


class CNF:
    def __init__(self, variables):
        self.variables = variables
        self.clauses = []

    def new(self):
        self.variables += 1
        return self.variables

    def at_most(self, literals, cap, gate=None):
        """A prefix counter. Only its final restriction is conditional on gate."""
        clause = () if gate is None else (-gate,)
        if cap < 0:
            self.clauses.append(clause)
            return
        if cap >= len(literals):
            return
        if cap == 0:
            self.clauses.extend((*clause, -x) for x in literals)
            return
        previous = []
        for x in literals:
            current = [self.new() for _ in range(min(cap + 1, len(previous) + 1))]
            self.clauses.append((-x, current[0]))
            self.clauses.extend((-a, b) for a, b in zip(previous, current))
            self.clauses.extend((-x, -a, b) for a, b in zip(previous, current[1:]))
            previous = current
        self.clauses.append((*clause, -previous[cap]))

    def write(self, path):
        with path.open("w", encoding="ascii", newline="\n") as out:
            out.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            out.writelines(" ".join(map(str, (*clause, 0))) + "\n" for clause in self.clauses)


def fixed_cost(mask):
    return sum(m * excess(mask, fixed) for fixed, m in zip(FIXED, MULTIPLICITY))


def capacity(mask, multiplicity):
    return 5 - 3 * (multiplicity - 1) - sum(
        m * excess(mask, fixed) for fixed, m in zip(FIXED, MULTIPLICITY) if fixed != mask
    )


def build(target, triples, light=False, required=None):
    pool = {
        mask for support in combinations(COLUMNS, 4)
        if (mask := sum(support)) not in FIXED and all(mask & fixed for fixed in FIXED)
        and fixed_cost(mask) <= 5
    }
    ids = {mask: i for i, mask in enumerate(sorted(pool), 1)}
    cnf = CNF(len(ids))
    if required is not None:
        cnf.clauses.append((ids[required],))
    cnf.at_most([-i for i in ids.values()], len(ids) - target)
    for mask, i in ids.items():
        cnf.at_most([j for other, j in ids.items() if other != mask and mask & other
                     for _ in range(excess(mask, other))], 5 - fixed_cost(mask), gate=i)
        cnf.clauses.extend((-i, -j) for other, j in ids.items() if i < j and not mask & other)
    for mask, m in zip(FIXED, MULTIPLICITY):
        cnf.at_most([i for other, i in ids.items() for _ in range(excess(mask, other))],
                    capacity(mask, m))
    for col in COLUMNS:
        remaining = 12 - sum(m for fixed, m in zip(FIXED, MULTIPLICITY) if col & fixed)
        cnf.at_most([i for mask, i in ids.items() if col & mask], remaining)
    if triples:
        # The physical triple-overlap matching leaves each distinct row at most one partner.
        for mask in (*FIXED, *ids):
            partners = [i for other, i in ids.items() if excess(mask, other) == 2]
            fixed_partners = sum(excess(mask, other) == 2 for other in FIXED)
            cnf.at_most(partners, 1 - fixed_partners, gate=ids.get(mask))
    if light:
        gates = {}
        for a, b in combinations((*FIXED, *ids), 2):
            if excess(a, b) != 2:
                continue
            pair = tuple(-ids[row] for row in (a, b) if row in ids)
            left, right = a & ~b, b & ~a
            if any(row & (left | right) == left | right for row in FIXED):
                cnf.clauses.append(pair)
                continue
            cnf.clauses.extend((*pair, -i) for row, i in ids.items()
                               if row & (left | right) == left | right)
            bound = 2 if a in FIXED[:4] or b in FIXED[:4] else 4
            for col in (left, right):
                if (col, bound) not in gates:
                    gate = cnf.new()
                    fixed = sum(m for row, m in zip(FIXED, MULTIPLICITY) if row & col)
                    cnf.at_most([i for row, i in ids.items() if row & col], bound - fixed, gate)
                    gates[col, bound] = gate
                cnf.clauses.append((*pair, gates[col, bound]))
    return ids, cnf


def validate_witness(selected, target, triples, light):
    assert len(selected) >= target
    rows = (*FIXED, *selected)
    copies = (*MULTIPLICITY, *((1,) * len(selected)))
    assert len(rows) == len(set(rows))
    assert all(a.bit_count() == 4 for a in rows)
    assert all(a & b for a, b in combinations(rows, 2))
    assert all(sum(m for a, m in zip(rows, copies) if a & col) <= 12 for col in COLUMNS)
    for a, multiplicity in zip(rows, copies):
        assert 3 * (multiplicity - 1) + sum(
            m * excess(a, b) for b, m in zip(rows, copies) if b != a
        ) <= 5
        if triples:
            assert sum(excess(a, b) == 2 for b in rows) <= 1
    if light:
        for a, b in combinations(rows, 2):
            if excess(a, b) != 2:
                continue
            left, right = a & ~b, b & ~a
            bound = 2 if a in FIXED[:4] or b in FIXED[:4] else 4
            assert not any(row & (left | right) == left | right for row in rows)
            assert all(sum(m for row, m in zip(rows, copies) if row & col) <= bound
                       for col in (left, right))


def run(solver, target, triples, light, seconds, retain, required):
    ids, cnf = build(target, triples, light, required)
    result = {
        "target": target, "triples": triples, "light": light, "fixed": dict(zip(FIXED, MULTIPLICITY)),
        "required": required,
        "candidates": len(ids), "variables": cnf.variables, "clauses": len(cnf.clauses),
        "wall_limit_s": seconds,
    }
    with TemporaryDirectory(prefix="lemma-two-core-") as tmp:
        source, proof = Path(tmp) / "geometry_a.cnf", Path(tmp) / "geometry_a.lrat"
        cnf.write(source)
        result["cnf_sha256"] = sha256(source.read_bytes()).hexdigest()
        command = [str(solver), "--lrat", "--no-binary", str(source), str(proof)]
        start = perf_counter()
        try:
            solver_run = subprocess.run(command, capture_output=True, text=True, timeout=seconds)
        except subprocess.TimeoutExpired:
            result["status"] = "timeout"
        else:
            result["returncode"] = solver_run.returncode
            if solver_run.returncode == 10:
                result["status"] = "sat"
                assignment = {int(token) for line in solver_run.stdout.splitlines() if line.startswith("v ")
                              for token in line[2:].split()}
                selected = [mask for mask, i in ids.items() if i in assignment]
                validate_witness(selected, target, triples, light)
                assert required is None or required in selected
                result["witness"] = selected
            elif solver_run.returncode == 20:
                result["status"] = "unsat"
                data = proof.read_bytes()
                result["lrat_bytes"] = len(data)
                result["lrat_sha256"] = sha256(data).hexdigest()
                steps = data.splitlines()
                result["lrat_steps"] = len(steps)
                result["lrat_deletions"] = sum(b" d " in step for step in steps)
                if retain is not None:
                    retain.with_suffix(".cnf").write_bytes(source.read_bytes())
                    retain.with_suffix(".lrat").write_bytes(data)
            else:
                result["status"] = "solver_error"
                result["solver_output"] = (solver_run.stdout + solver_run.stderr)[-2000:]
        result["solver_wall_s"] = round(perf_counter() - start, 3)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", type=Path, required=True)
    parser.add_argument("--target", type=int, default=11)
    parser.add_argument("--triples", action="store_true")
    parser.add_argument("--light", action="store_true")
    parser.add_argument("--seconds", type=float, default=15)
    parser.add_argument("--retain", type=Path)
    parser.add_argument("--require", type=int)
    args = parser.parse_args()
    if not 1 <= args.target <= 11 or not 0 < args.seconds <= 15:
        parser.error("target must be 1 to 11 and seconds must be positive and at most 15")
    print(json.dumps(run(args.solver.resolve(), args.target, args.triples or args.light,
                         args.light, args.seconds, args.retain, args.require)))
