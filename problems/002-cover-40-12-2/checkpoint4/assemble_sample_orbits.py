"""Emit finite geometry checks and an assembly for a marked-sample orbit plan."""
import argparse
import json
from pathlib import Path


def lean_list(items):
    return "[" + ",".join(map(str, items)) + "]"


def emit(plan, output):
    case = plan["case"]
    fixed = plan["fixed_base"]
    layout = fixed[:5]
    doubles = len(fixed) - 5
    assert 2 <= doubles <= 4 and len(set(layout)) == 5
    branches = plan["branches"]
    terminal = plan["terminal"]
    catalogue = plan["catalogue_module"]
    geometry = f"TwentySampleLayout{case}OrbitGeometry"
    scaffold = f"TwentySampleLayout{case}OrbitScaffold"
    final = f"TwentySampleLayout{case}OrbitFinal"
    namespace = f"CoverForty.TwentySample.CleanOrbit.Layout{case}"
    required_target = 14 - doubles
    terminal_target = 15 - 3 * doubles
    assert terminal["target"] == terminal_target

    def write(module, text):
        (output / f"{module}.lean").write_text(text, encoding="utf-8", newline="\n")

    static = f"""import {catalogue}

namespace {namespace}
open Finset Incidence SmallCore BranchPrice GradedPrice

set_option maxRecDepth 30000

def multiplicity : Nat := {doubles}
def marking : Fin 5 → Nat := !{lean_list(layout)}

theorem multiplicity_mem : multiplicity ∈ ([2,3,4] : List Nat) := by decide +kernel

theorem marking_mem : marking ∈ layouts multiplicity := by decide +kernel

private theorem normalization_valid : ∀ w ∈ normalizations,
    w.Valid multiplicity marking := by decide +kernel

def gone0 : List Nat := []
"""
    signature = []
    proof_steps = []
    imports = []
    theorem_args = []
    gone = set()
    for i, branch in enumerate(branches):
        root = branch["required"]
        orbit = plan["catalogue"]["classes"][str(root)]
        pool = branch["pool"]
        assert set(branch["assumed_gone"]) == gone
        assert branch["base"] == [root, *fixed]
        assert branch["remaining_target"] == required_target
        assert root in orbit and not gone.intersection(orbit)
        gone.update(orbit)
        static += f"""
def orbit{i} : List Nat := {lean_list(orbit)}
def gone{i+1} : List Nat := gone{i} ++ orbit{i}
def pool{i} : List Nat := {lean_list(pool)}

theorem root{i}_small : ({root} : Nat) < 2^15 := by decide +kernel

theorem root{i}_fresh : extra marking (maskRow {root}) := by decide +kernel

theorem pool{i}_covers : ∀ m ∈ rankFourCodes, m ≠ {root} →
    m ∉ numericFixedCodes multiplicity marking → m ∉ gone{i} →
    (∀ b ∈ {root} :: numericFixedCodes multiplicity marking, m &&& b ≠ 0) →
    m ∈ pool{i} := by decide +kernel

theorem orbit{i}_witness : ∀ m ∈ orbit{i}, MarkedOrbitWitness multiplicity marking m {root} := by
  have coverage : ∀ m ∈ orbit{i}, ∃ w ∈ normalizations, w.source = m ∧ w.target = {root} :=
    by decide +kernel
  intro m hm
  obtain ⟨w, hw, hs, ht⟩ := coverage m hm
  simpa only [hs, ht] using (OrbitMove.toWitness (normalization_valid w hw))
"""
        signature.append(f"    (empty{i} : EmptyPacking (14-multiplicity) ({root} :: numericFixedCodes multiplicity marking) pool{i})")
        proof_steps.append(f"""  have excluded{i+1} : OrbitExcluded multiplicity marking gone{i+1} :=
    excluded_append_orbit excluded{i}
      (by
        intro M model
        exact no_root_of_empty_after multiplicity_mem marking_mem excluded{i} root{i}_small root{i}_fresh
          pool{i} pool{i}_covers empty{i} model)
      orbit{i}_witness""")
        module = branch["final_module"]
        imports.append(module)
        theorem_args.append(module.removeprefix("TwentySample").removesuffix("Assemble") + ".empty")

    terminal_module = terminal["module"]
    imports.append(terminal_module)
    theorem_args.append(terminal_module.removeprefix("TwentySample") + ".empty")
    total = len(branches)
    static += f"""
def terminalPool : List Nat := {lean_list(terminal["pool"])}

theorem terminal_covers : ∀ m ∈ rankFourCodes,
    m ∉ numericFixedCodes multiplicity marking → m ∉ gone{total} →
    markedCleanCode multiplicity marking m →
    fastRowTest (m :: numericFixedCodes multiplicity marking) = true →
    m ∈ terminalPool := by decide +kernel

end {namespace}
"""
    write(geometry, static)
    parameters = "\n".join(signature)
    proof = "\n".join(proof_steps)
    write(scaffold, f"""import {geometry}

namespace {namespace}
open SmallCore

theorem no_layout_of_branches
{parameters}
    (terminal : EmptyPacking (15-3*multiplicity) (numericFixedCodes multiplicity marking) terminalPool) :
    ∀ M, ¬ SampleModel multiplicity marking M := by
  have excluded0 : OrbitExcluded multiplicity marking gone0 := excluded_nil multiplicity marking
{proof}
  exact no_layout_of_clean_empty multiplicity_mem marking_mem excluded{total} terminalPool
    terminal_covers terminal

#print axioms no_layout_of_branches
end {namespace}
""")
    import_text = "\n".join(f"import {module}" for module in imports)
    args = "\n".join(f"    ColorTree.{arg}" for arg in theorem_args)
    write(final, f"""import {scaffold}
{import_text}

namespace {namespace}

theorem no_layout : ∀ M, ¬ SampleModel {doubles} !{lean_list(layout)} M :=
  no_layout_of_branches
{args}

#print axioms no_layout
end {namespace}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    emit(json.loads(args.plan.read_text(encoding="utf-8")), args.output)


if __name__ == "__main__":
    main()
