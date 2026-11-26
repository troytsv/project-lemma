import FivePackingConflict

namespace CoverForty.SmallCore
open Finset Incidence BranchPrice GradedPrice

/-- A local conflict in a selected low population, independent of its base. -/
inductive MatchedConflict where
  | resource (reason : BadPacking)
  | fork (pivot left right : Nat)

def MatchedConflict.Fails (rows : List Nat) : MatchedConflict → Prop
  | .resource reason => reason.Fails rows
  | .fork p a b => p ∈ rows ∧ a ∈ rows ∧ b ∈ rows ∧ a ≠ b ∧ a < 2^15 ∧ b < 2^15 ∧
      maskRank (p &&& a) = 3 ∧ maskRank (p &&& b) = 3

instance (rows : List Nat) (c : MatchedConflict) : Decidable (c.Fails rows) := by
  cases c <;> unfold MatchedConflict.Fails <;> infer_instance

theorem MatchedConflict.refutes {rows : List Nat} (c : MatchedConflict) (fails : c.Fails rows) :
    ¬ PrefixGood (rowsOfMasks rows) := by
  intro fit
  cases c with
  | resource reason => exact reason.refutes fails (resourceFit_of_good fit)
  | fork p a b =>
    obtain ⟨hp,ha,hb,ne,ca,cb,hpa,hpb⟩ := fails
    have member (i : Nat) (h : i ∈ rows) : maskRow i ∈ (rowsOfMasks rows).toFinset := by
      simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) h
    have eq := fit.2.2.1 _ (member p hp) _ (member a ha) _ (member b hb)
      (by simpa only [maskRank_eq,maskRow_and] using hpa)
      (by simpa only [maskRank_eq,maskRow_and] using hpb)
    exact ne (FivePacking.mask_injective ca cb eq)

/-- These twenty-row selections pass the ordinary incidence-budget search in
the two surviving five-core configurations, but each contains a forbidden fork. -/
theorem budget_only_controls :
    ¬ PrefixGood (rowsOfMasks [170,212,263,537,1121,170,212,263,537,1121,
      2092,4121,10369,8289,2124,6273,18561,16391,2098,2130]) ∧
    ¬ PrefixGood (rowsOfMasks [195,269,534,1066,2097,195,269,534,1066,2097,
      4184,432,8280,1172,16472,680,2188,4196,8292,16484]) :=
  ⟨(MatchedConflict.fork 10369 6273 18561).refutes (by decide +kernel),
   (MatchedConflict.fork 4184 8280 16472).refutes (by decide +kernel)⟩

#print axioms MatchedConflict.refutes
end CoverForty.SmallCore
