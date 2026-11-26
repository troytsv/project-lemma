"""Emit packing certificates for the remaining exact-five and exact-six layouts."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from time import process_time

from six_boundary_probe import CATALOGUE, FIVES, hit, run

OUTPUT = Path(__file__).resolve().parent.parent / "formal"
CHUNK = 16
BATCH = 4


def values(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def array(xs):
    return "#[" + ",\n  ".join(xs) + "]"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("representative", type=int)
    parser.add_argument("--doubles", type=int, choices=(5, 6), default=6)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    names = {6: {1: "SixFirst", 2: "SixSecond"}, 5: {3: "FiveThird", 4: "FiveFourth"}}
    if args.representative not in names[args.doubles]:
        parser.error("supported representatives are 1 and 2 at six doubles, 3 and 4 at five")
    name = names[args.doubles][args.representative]
    target = 20 - 2 * args.doubles
    batch = BATCH if args.doubles == 6 else 16
    started = process_time()
    case_index = args.representative - 1
    catalogue = "six" if args.doubles == 6 else "five"
    core = json.loads((CATALOGUE / f"{catalogue}_line_representatives.json").read_text())[case_index]
    code_source = (f"CoreExtend.sixRepresentatives[{case_index}]!" if args.doubles == 6
                   else "!" + values(core))
    nodes = []
    actions = {}

    def collect(masks, chosen, pool, kept, kind, fields):
        nodes.append((masks, chosen[::-1], kept, kind, fields))
        return len(nodes) - 1

    summary = run(core, target, args.doubles == 6, False, True, started + 30, collect)
    if summary["survivors"] or not nodes:
        raise ValueError("unexpected search structure")
    patterns = nodes[-1][0]

    @cache
    def reason(selected):
        rows = core * 2 + list(selected)
        types = sorted(set(rows))
        for r, s in combinations(types, 2):
            if not hit(r, s):
                return f".basic (.miss {r} {s})"
        for r in types:
            if sum(hit(r, s) - 1 for s in rows) > 8:
                return f".basic (.charge {r})"
        for i in range(15):
            if sum(r >> i & 1 for r in rows) > 12:
                return f".basic (.load {i})"
        for r in types:
            others = [s for s in types if hit(r, s) == 3]
            if len(others) >= 2:
                return f".triple {r} {others[0]} {others[1]}"
        return None

    @cache
    def explain(indices):
        small = [patterns[i] for i in indices]
        for row in small[:]:
            test = tuple(x for x in small if x != row)
            if reason(test):
                small = list(test)
        result = reason(tuple(small))
        if result is None:
            raise ValueError(f"missing conflict for {indices}")
        return f"⟨{values(small)},{result}⟩"

    def obstruction(xs):
        return explain(tuple(sorted(set(xs))))

    declared = {}

    def state(index, live):
        declared[index] = live
        _, _, kept, kind, fields = nodes[index]
        if kind == "split":
            orbit = {i for i, _ in fields["moves"]}
            state(fields["left"], [i for i in kept if i not in orbit])
            state(fields["right"], [i for i in kept if i != fields["pick"]])

    state(len(nodes) - 1, list(range(len(patterns))))
    states, code = [], []
    terminal = []
    leaf_checks = []
    for index, (_, chosen, kept, kind, fields) in enumerate(nodes):
        live = declared[index]
        states.append(f"⟨{values(patterns[i] for i in chosen)},{values(patterns[i] for i in live)}⟩")
        drops = [f"({patterns[i]},{obstruction([i, *chosen])})" for i in live if i not in kept]
        if kind == "count":
            rule = ".count"
        elif kind == "boundary":
            low = [patterns[i] for i in chosen]
            rule = f".boundary {len(terminal)}"
            terminal.append(low)
            physical = core * 2 + low
            room = {r: 8 - sum(hit(r,t) - 1 for t in physical) for r in set(physical)}
            loads = [sum(r >> i & 1 for r in physical) for i in range(15)]
            high = [m for m in FIVES if all(0 < hit(m,r) <= 1 + q for r,q in room.items())
                    and all(v < 12 for i,v in enumerate(loads) if m >> i & 1)]
            if not high:
                witness = ".emptyPool"
            elif unpaid := next((r for r,q in sorted(room.items()) if q and all(hit(m,r) == 1 for m in high)), None):
                witness = f".unpayable {unpaid}"
            elif (forced := next((i for i in range(15) if all(m >> i & 1 for m in high)), None)) is not None:
                witness = f".forced {forced}"
            else:
                missing = next(i for i,v in enumerate(loads) if v < 12 and all(not (m >> i & 1) for m in high))
                witness = f".missing {missing}"
            leaf_checks.append(witness)
        elif kind == "color":
            bins = []
            for group in fields["bins"]:
                ordered = sorted(group, key=patterns.__getitem__)
                clashes = [f"({patterns[i]},{patterns[j]},{obstruction([i,j,*chosen])})"
                           for i,j in combinations(ordered,2)]
                bins.append(f"⟨{values(patterns[i] for i in ordered)},{values(clashes)}⟩")
            rule = f".color {values(bins)}"
        else:
            moves = []
            for i, action in fields["moves"]:
                number = actions.setdefault(action, len(actions))
                moves.append(f"({patterns[i]},{number})")
            rule = f".split {patterns[fields['pick']]} {values(moves)} {fields['left']} {fields['right']}"
        code.append(f"⟨{values(patterns[i] for i in kept)},{values(drops)},{rule}⟩")

    def write(name, lines):
        (args.output / (name + ".lean")).write_text("\n".join(lines) + "\n", encoding="utf-8")

    parts = (len(nodes) + CHUNK - 1) // CHUNK
    modules = []
    body = ["-- Generated by checkpoint3/six_packing_tree.py.", "import SixPackingLeaf",
            f"namespace CoverForty.{name}", "open Incidence SixPacking FivePacking",
            "set_option maxRecDepth 100000",
            f"def codes : Fin {args.doubles} → ℕ := {code_source}",
            f"def rootPool : List ℕ := {values(patterns)}",
            "def terminals : Array (List ℕ) := " + array(values(x) for x in terminal),
            "def terminal (i : ℕ) : List ℕ := terminals[i]?.getD []",
            "def witnesses : Array BoundaryWitness := " + array(leaf_checks),
            "def witness (i : ℕ) : BoundaryWitness := witnesses[i]?.getD .emptyPool",
            "def permutations : Array (Block → Block) := " + array("!" + values(action) for action in actions),
            "def actions (i : ℕ) : Block → Block := permutations[i]?.getD id"]
    for nm, entries, shape, default in (
            ("state", states, "Bounds", "⟨[],[]⟩"),
            ("program", code, "SixPacking.Instruction", "⟨[],[],.count⟩")):
        for k in range(parts):
            body.extend([f"private def {nm}{k} : Array {shape} :=",
                         array(entries[k*CHUNK:(k+1)*CHUNK])])
        arr = array(f"{nm}{k}" for k in range(parts))
        body.append(f"def {nm} (i : ℕ) : {shape} := (({arr})[i/{CHUNK}]?.getD #[])[i%{CHUNK}]?.getD {default}")
    write(name+"Data", body + [f"end CoverForty.{name}"])
    for k0 in range(0,parts,batch):
        module = f"{name}Check{k0//batch}"
        modules.append(module)
        lines = [f"import {name}Data", f"namespace CoverForty.{name}",
                 "open SixPacking", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
        for k in range(k0,min(k0+batch,parts)):
            lines.extend([f"theorem checked{k} : ∀ t : Fin {CHUNK}, let i := {k}*{CHUNK}+t.val",
                          f"    i < {len(nodes)} → (program i).Valid codes {target} terminal actions state i := by decide +kernel"])
        write(module, lines + [f"end CoverForty.{name}"])

    top = [f"import {mod}" for mod in modules]
    top.extend([f"namespace CoverForty.{name}", "open SixPacking",
               f"theorem checked (i : Nat) (hi : i < {len(nodes)}) :",
               f"    (program i).Valid codes {target} terminal actions state i := by",
               f"  have tables : ∀ q : Fin {parts}, ∀ r : Fin {CHUNK}, let j := q.val*{CHUNK}+r.val",
               f"      j < {len(nodes)} → (program j).Valid codes {target} terminal actions state j := by",
               "    intro q", "    fin_cases q"])
    top.extend(f"    · exact checked{k}" for k in range(parts))
    top.extend([f"  have eq : i/{CHUNK}*{CHUNK} + i%{CHUNK} = i := by omega",
                f"  have h := tables ⟨i/{CHUNK},by omega⟩ ⟨i%{CHUNK},by omega⟩",
                "  simpa only [eq] using h (eq.symm ▸ hi)",
                f"end CoverForty.{name}"])
    write(name+"Checked", top)

    for k0 in range(0,len(terminal),batch):
        lines = [f"import {name}Data", f"namespace CoverForty.{name}",
                 "open SixPacking SmallCore BranchPrice", "set_option maxRecDepth 100000",
                 "set_option maxHeartbeats 0"]
        for k in range(k0,min(k0+batch,len(terminal))):
            lines.extend([f"theorem leaf{k} : ¬ State codes {target} (terminal {k}) [] :=",
                          f"  boundary_refuted codes (by decide) (by decide) (by decide +kernel)",
                          f"    (witness {k}) (by decide +kernel)"])
        write(f"{name}Leaf{k0//batch}", lines + [f"end CoverForty.{name}"])
    print(f"{len(terminal)} boundary leaves")
    print(f"{len(nodes)} nodes, {len(actions)} stored coordinate permutations, {explain.cache_info().currsize} local queries, CPU {process_time()-started:.3f} s")


if __name__ == "__main__":
    main()
