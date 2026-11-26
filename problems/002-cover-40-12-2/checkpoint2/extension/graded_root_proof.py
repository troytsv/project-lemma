"""Generate small kernel obligations for initialization of a graded proof tree."""
from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path

from lean_graded_seven import HERE, list_term, refine


def emit(core, namespace):
    def lows(axes):
        result = []
        for secondaries in combinations(axes, 3):
            m = (1 << (axes.start - 1)) + sum(1 << i for i in secondaries)
            if all(m & t for t in core):
                result.append(m)
        return result

    lines = ["import GradedNumeric", "", f"namespace CoverForty.{namespace}",
             "open Incidence BranchPrice GradedPrice", "set_option maxRecDepth 100000",
             "set_option maxHeartbeats 0", f"def core : Fin {len(core)} → ℕ := !{list_term(core)}",
             f"private def axes : List ℕ := {list_term(core)}",
             "private theorem seeds : List.ofFn core = axes := by decide +kernel",
             "private def hit (m : Nat) := axes.all (fun t => (m &&& t) != 0)", ""]
    groups = [lows(range(i+1, 15)) for i in range(15)]
    for i, group in enumerate(groups):
        lines.extend([f"private def coords{i} : List Block := {list_term(range(i,15))}",
                      f"private def lows{i} : List ℕ := {list_term(group)}"])
    lines += ["private def coords15 : List Block := []",
              "private theorem range_eq : List.finRange 15 = coords0 := by decide +kernel",
              "private theorem lowEnd : (chooseMasks coords15 4).filter hit = [] := by rfl"]
    last = "lowEnd"
    for i in reversed(range(15)):
        lines += [f"private theorem lowStep{i} :",
                  f"    ((chooseMasks coords{i+1} 3).map (fun m => m ||| 2^{i})).filter hit = lows{i} := by decide +kernel",
                  f"private theorem lowTail{i} :",
                  f"    (chooseMasks coords{i} 4).filter hit = {list_term(sum(groups[i:], []))} := by",
                  f"  change (((chooseMasks coords{i+1} 3).map (fun m => m ||| 2^{i})) ++ chooseMasks coords{i+1} 4).filter hit = _",
                  f"  rw [List.filter_append,lowStep{i},{last}]", "  rfl"]
        last = f"lowTail{i}"
    pool = (0,)
    lines.append("private def pool0 : List ℕ := [0]")
    for i, cut in enumerate(core):
        pool = refine(pool, cut)
        lines.extend([f"private def pool{i+1} : List ℕ := {list_term(pool)}",
                      f"private theorem trans{i+1} : refineSorted pool{i} {cut} = pool{i+1} := by decide +kernel"])
    lines.extend(["private theorem finalPool : initialSortedPool core = pool"+str(len(core))+" := by",
                  "  unfold initialSortedPool", "  rw [seeds]",
                  "  change "+ "([" + ",".join(map(str,core)) + "] : List ℕ).foldl refineSorted pool0 = _",
                  "  simp only [List.foldl_cons,List.foldl_nil," + ",".join(f"trans{i+1}" for i in range(len(core))) + "]",
                  "def root : State := ⟨axes ++ axes,axes," + list_term(sum(groups, [])) + f",pool{len(core)}⟩",
                  "theorem root_eq : State.initial core = root := by", "  unfold State.initial root",
                  "  rw [seeds,range_eq,finalPool]", "  exact congrArg (fun ls => State.mk (axes ++ axes) axes ls _) lowTail0",
                  "#print axioms root_eq", f"end CoverForty.{namespace}"])
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("case", type=int, choices=(1, 3, 4))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    core = json.loads((HERE / "graded-seven.json").read_bytes())[args.case - 1]["core"]
    args.output.write_text(emit(core, f"SevenInit{args.case}"), encoding="utf-8")
