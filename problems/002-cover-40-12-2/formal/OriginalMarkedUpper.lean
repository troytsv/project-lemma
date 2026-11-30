import TwentySampleFirstMarking
import TwentySampleLayout1OrbitFinal
import TwentySampleLayout2OrbitFinal
import TwentySampleLayout3OrbitFinal
import TwentySampleLayout4OrbitFinal
import TwentySampleLayout5OrbitFinal
import TwentySampleLayout6OrbitFinal
import TwentySampleLayout7OrbitFinal
import TwentySampleLayout8OrbitFinal
import TwentySampleLayout9OrbitFinal
import TwentySampleLayout10OrbitFinal
import TwentySampleLayout11OrbitFinal
import TwentySampleLayout12OrbitFinal
import TwentySampleLayout13OrbitFinal
import TwentySampleLayout14OrbitFinal
import TwentySampleLayout15OrbitFinal
import Lean

namespace CoverForty.OriginalMarkedUpper

open Lean Elab Tactic
open Incidence SmallCore CoreExtend TwentySample

private def lowerName : Name := `CoverForty.Incidence.at_least_two_doubles

/-- Expand just the marked normalization path whose prerequisites change.
The replacement is the explicit hypothesis in the theorem being elaborated.
Lean checks the resulting proof term as usual. -/
private def normalizationPath : List Name :=
  [`CoverForty.Incidence.universal_five_mark,
   `CoverForty.FiveOrbit.exact_two_or_three_marked,
   `CoverForty.FiveOrbit.exact_two_marked,
   `CoverForty.FiveOrbit.exact_three_marked,
   `CoverForty.CoreExtend.exact_four_marked,
   `CoverForty.CoreExtend.exact_four_survivors,
   `CoverForty.CoreExtend.marked_cases,
   `CoverForty.CoreExtend.nineteen_marked_layouts,
   `CoverForty.CoreExtend.sixteen_marked_layouts,
   `CoverForty.CoreExtend.sixteen_layout_contract]

private def factorNormalization (env : Environment) (lower : Expr) :
    Nat → Expr → Expr
  | 0, e => e
  | depth + 1, e => e.replace fun sub => do
    let .const name levels := sub.getAppFn | none
    if name == lowerName then
      if sub.getAppNumArgs == 3 then some lower else none
    else if normalizationPath.contains name then
      let .thmInfo theoremInfo ← env.find? name | none
      let value := theoremInfo.value.instantiateLevelParams theoremInfo.levelParams levels
      let specialized := value.beta sub.getAppArgs
      some (factorNormalization env lower depth specialized)
    else none

local elab "factor_marked_normalization " input:term " using " lower:term : tactic => do
  withMainContext do
    let input ← instantiateMVars (← elabTerm input (some (← getMainTarget)))
    let lower ← instantiateMVars (← elabTerm lower none)
    let proof := factorNormalization (← getEnv) lower normalizationPath.length input
    closeMainGoal `factor_marked_normalization proof

private theorem layouts_of_two {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (lower : 2 ≤ (ElevenCore.doubledTypes B).card) :
    let d := (ElevenCore.doubledTypes B).card
    d ∈ ([2, 3, 4] : List ℕ) ∧ ∃ R ∈ layouts d, ∃ τ : Equiv.Perm Block,
      ∃ p : Fin 5 ↪ Point, (∀ i, (row B (p i)).map τ.toEmbedding = BranchPrice.maskRow (R i)) ∧
        ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ marked d i := by
  factor_marked_normalization (sixteen_layout_contract full cov) using lower

-- The two private lemmas are the reusable kernel-proved part of extracting a sample.
local elab "sample_from_marked" : term =>
  pure <| mkConst (((Name.num `_private.TwentySampleModel 0).append
    `CoverForty.TwentySample.of_marked))

local elab "marked_row_transport" : term =>
  pure <| mkConst (((Name.num `_private.TwentySampleModel 0).append
    `CoverForty.TwentySample.doubles_at))

private theorem sample_of_two {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (lower : 2 ≤ (ElevenCore.doubledTypes B).card) :
    ∃ d ∈ ([2, 3, 4] : List ℕ), ∃ R ∈ layouts d, ∃ M, SampleModel d R M := by
  obtain ⟨ds, R, mem, τ, p, align, copies⟩ := layouts_of_two full cov lower
  exact ⟨_, ds, R, mem, sample_from_marked (fun i => full (τ.symm i)) (relabel_cov cov τ) ds
    (relabel_doubled_card B τ) mem p (fun j => (relabel_row B τ _).trans (align j))
    (fun j => (marked_row_transport B τ (p j)).trans (copies j))⟩

/-- The checked marked exclusions force at most one doubled type in a full cover. -/
theorem allOne {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) :
    (ElevenCore.doubledTypes B).card ≤ 1 := by
  by_contra! lower
  obtain ⟨d, ds, R, mem, M, model⟩ := sample_of_two full cov lower
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ds
  rcases ds with rfl | rfl | rfl
  · change R ∈ [![170,212,263,537,1121], ![170,263,212,537,1121], ![263,537,170,212,1121],
      ![195,269,534,1066,2097], ![269,534,195,1066,2097], ![269,2097,195,534,1066]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact CleanOrbit.Layout10.no_layout M model
    · exact CleanOrbit.Layout11.no_layout M model
    · exact CleanOrbit.Layout12.no_layout M model
    · exact CleanOrbit.Layout13.no_layout M model
    · exact CleanOrbit.Layout14.no_layout M model
    · exact CleanOrbit.Layout15.no_layout M model
  · change R ∈ [![170,212,263,537,1121], ![170,263,212,537,1121], ![263,537,170,212,1121],
      ![195,269,534,1066,2097], ![269,534,195,1066,2097], ![269,2097,195,534,1066]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact CleanOrbit.Layout4.no_layout M model
    · exact CleanOrbit.Layout5.no_layout M model
    · exact CleanOrbit.Layout6.no_layout M model
    · exact CleanOrbit.Layout7.no_layout M model
    · exact CleanOrbit.Layout8.no_layout M model
    · exact CleanOrbit.Layout9.no_layout M model
  · change R ∈ [![212,263,537,1121,170], ![170,212,537,1121,263],
      ![269,534,1066,2097,195], ![195,534,1066,2097,269]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact no_first_marking M model
    · exact CleanOrbit.Layout1.no_layout M model
    · exact CleanOrbit.Layout2.no_layout M model
    · exact CleanOrbit.Layout3.no_layout M model

/-- Search both types and proof values, including opaque theorem bodies. -/
private partial def audit (env : Environment) (pending : List Name) : StateT NameSet CoreM Unit := do
  match pending with
  | [] => pure ()
  | name :: rest =>
    if (← get).contains name then
      audit env rest
    else
      if name == lowerName || name == `CoverForty.no_fifteen ||
          name == `CoverForty.TwentySample.unrestricted_sample then
        throwError "marked upper bound unexpectedly depends on {name}"
      modify (·.insert name)
      let some decl := env.find? name | throwError "unknown dependency {name}"
      if let .axiomInfo _ := decl then
        unless [`propext, `Classical.choice, `Quot.sound].contains name do
          throwError "marked upper bound depends on an unexpected axiom {name}"
      let next := decl.getUsedConstantsAsSet.toList
      audit env (next ++ rest)

/-- Check that the proof of `root` uses the stated lemmas and avoids the original
exclusion and lower-bound routes. The check also enforces the axiom allowlist. -/
def auditDependencies (root : Name) (required : List Name := []) :
    Command.CommandElabM Unit := do
  let (_, deps) ← Command.liftCoreM <|
    (audit (← getEnv) [root]).run {}
  for name in required do
    unless deps.contains name do
      throwError "proof of {root} does not use required declaration {name}"
  logInfo m!"Proof of {root} checked against {deps.toArray.size} transitive constants."

run_cmd auditDependencies `CoverForty.OriginalMarkedUpper.allOne

#print axioms allOne

end CoverForty.OriginalMarkedUpper
