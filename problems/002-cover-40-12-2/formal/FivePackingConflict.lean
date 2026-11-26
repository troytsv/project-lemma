import PackingWitness
import FivePacking

namespace CoverForty.FivePacking
open Finset SmallCore Incidence BranchPrice

def baseCodes : List ℕ := [15,113,897,1170,7169,15,113,897,1170,7169]

structure Conflict where
  chosen : List ℕ
  reason : BadPacking

def Conflict.Valid (c : Conflict) : Prop :=
  c.chosen.Nodup ∧ (∀ m ∈ c.chosen, m < 2^15) ∧ c.reason.Fails (baseCodes ++ c.chosen)

instance (c : Conflict) : Decidable c.Valid := by unfold Conflict.Valid; infer_instance

def support (ms : List ℕ) : Finset Mask := (ms.map maskRow).toFinset

theorem base_codes_eq : rowsOfMasks baseCodes = base := by
  decide +kernel

theorem mask_injective {a b : ℕ} (ha : a < 2^15) (hb : b < 2^15) (eq : maskRow a = maskRow b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lo : i < 15
  · have h : (⟨i,lo⟩ : Block) ∈ maskRow a ↔ (⟨i,lo⟩ : Block) ∈ maskRow b := by rw [eq]
    simp only [mem_maskRow] at h
    exact Bool.eq_iff_iff.mpr h
  · have pow : 2^15 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le pow),Nat.testBit_lt_two_pow (hb.trans_le pow)]

theorem Conflict.refutes (c : Conflict) (checked : c.Valid)
    {F : Finset Mask} (contains : support c.chosen ⊆ F) : ¬ ok F := by
  have distinct := checked.1.map_on (f := maskRow) (fun x hx y hy eq =>
    mask_injective (checked.2.1 x hx) (checked.2.1 y hy) eq)
  have rule := c.reason.refutes checked.2.2
  intro good
  have localFit := fixed_base_hereditary base F good _ contains
  apply rule
  have eq : rowsOfMasks (baseCodes ++ c.chosen) = base + (support c.chosen).val := by
    rw [← base_codes_eq]
    simp only [rowsOfMasks,support,List.map_append]
    rw [← List.dedup_eq_self.mpr distinct]
    simp
  exact eq.symm ▸ localFit

#print axioms Conflict.refutes
end CoverForty.FivePacking
