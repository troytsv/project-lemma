import PackingResources
import GradedNumeric

namespace CoverForty.SmallCore
open Finset Incidence BranchPrice GradedPrice

/-- A short, checkable reason why a multiset of actual row masks is impossible. -/
inductive BadPacking where
  | miss (a b : ℕ)
  | charge (a : ℕ)
  | load (i : Block)

def BadPacking.Fails (masks : List ℕ) : BadPacking → Prop
  | .miss a b => a ∈ masks ∧ b ∈ masks ∧ a &&& b = 0
  | .charge a => a ∈ masks ∧ 8 < (masks.map (maskExtra a)).sum
  | .load i => 12 < (masks.map (fun m => bitUse m i)).sum

instance (masks : List ℕ) (w : BadPacking) : Decidable (w.Fails masks) := by
  cases w <;> unfold BadPacking.Fails <;> infer_instance

def rowsOfMasks (masks : List ℕ) : Prefix := (masks.map maskRow : List Mask)

theorem BadPacking.refutes {masks : List ℕ} (w : BadPacking) (failed : w.Fails masks) :
    ¬ resourceFit (rowsOfMasks masks) := by
  intro valid
  have member (a : ℕ) (mem : a ∈ masks) : maskRow a ∈ (rowsOfMasks masks).toFinset := by
    simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) mem
  cases w with
  | miss a b =>
    obtain ⟨ha,hb,eq⟩ := failed
    have hits := valid.2.1 _ (member a ha) _ (member b hb)
    rw [← maskRow_and,eq] at hits
    simp [maskRow] at hits
  | charge a =>
    obtain ⟨mem,tooLarge⟩ := failed
    have bound := valid.1 _ (member a mem)
    have eq : prefixCharge (rowsOfMasks masks) (maskRow a) = (masks.map (maskExtra a)).sum := by
      have f : maskExtra a = fun x => rowExcess (maskRow a) (maskRow x) :=
        funext (fun x => maskExtra_eq a x)
      simp [f,prefixCharge,rowsOfMasks,List.map_map,Function.comp_def]
    exact (Nat.not_lt_of_ge (eq ▸ bound)) tooLarge
  | load i =>
    have count : ∀ xs : List ℕ, prefixLoad (rowsOfMasks xs) i = (xs.map fun m => bitUse m i).sum := by
      intro xs
      induction xs with
      | nil => simp [prefixLoad,rowsOfMasks]
      | cons x xs ih =>
        by_cases hx : i ∈ maskRow x
        · have bit := (mem_maskRow x i).mp hx
          simp [prefixLoad,rowsOfMasks,bitUse,hx,bit] at ih ⊢
          omega
        · have bit : x.testBit i.val = false := Bool.eq_false_iff.mpr (fun h => hx ((mem_maskRow x i).mpr h))
          simpa [prefixLoad,rowsOfMasks,bitUse,hx,bit] using ih
    exact (Nat.not_lt_of_ge ((count masks) ▸ (valid.2.2 i))) failed

#print axioms BadPacking.refutes
end CoverForty.SmallCore
