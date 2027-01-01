import ShiftClasses
import ShiftResult

/-! The same subspace serves at every loss level and every budget. -/
namespace TriplePeriod.RotationCount.Stride

open Module
noncomputable section

variable {n d m c q : ℕ}

/-- Partition all n shifts by the row that they read. -/
def chart [NeZero d] (e : n = d*m) : Fin d × Fin m ≃ Fin n where
  toFun p := slot e p.1 p.2
  invFun s := (⟨s.val % d, Nat.mod_lt _ (NeZero.pos d)⟩,
    ⟨s.val / d, (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mpr
       (by rw [Nat.mul_comm m d, ← e]; exact s.isLt)⟩)
  left_inv := by
    rintro ⟨r,t⟩
    exact Prod.ext (Fin.ext (rem_slot e r t)) (Fin.ext (div_slot e r t))
  right_inv s := Fin.ext (Nat.mod_add_div s.val d)

def accepts (U : Submodule Bit (Word n)) (x : Word n) (s : Fin n) : Prop :=
  ∃ u ∈ U, ∀ i : ZMod n, x i = u (i - (s.val : ZMod n))

theorem entire_row [NeZero d] (e : n = d*m) (r : Fin d) (S : Finset (Fin n)) :
    (∀ s : Fin n, s.val % d = r.val → s ∈ S) ↔ ∀ t, chart e (r,t) ∈ S := by
  refine ⟨fun a t => a _ (rem_slot e r t), ?_⟩
  intro a s h
  obtain ⟨b,t,rfl⟩ := split_slot e s
  rw [rem_slot] at h
  have same : b = r := Fin.ext h
  subst b
  exact a t

theorem counted [NeZero d] (e : n = d*m) (S : Finset (Fin n)) :
    Classes.Whole (chart e) S = complete d S := by
  ext r
  rw [Classes.Whole, complete, Finset.mem_filter, Finset.mem_filter, entire_row e]

def LossProfile (U : Submodule Bit (Word n)) (c d m : ℕ) : Prop :=
  Profile U c d m ∧
  Function.Injective (fun s : Fin n => {x : Word n | accepts U x s}) ∧
  (∀ (S : Finset (Fin n)) (h : ℕ), Faults.Safe U S h ↔ h ≤ (complete d S).card) ∧
  ∀ h k : ℕ, (∃ S : Finset (Fin n), S.card ≤ k ∧ Faults.Safe U S h) ↔
    h ≤ d ∧ h * m ≤ k

theorem upgrade [NeZero d] (e : n = d*m) (size : 2 ≤ m)
    {U : Submodule Bit (Word n)} (p : Profile U c d m) : LossProfile U c d m := by
  have test : Classes.Test (chart e) (accepts U) := by
    intro S
    exact (p.2.1 S).trans (exists_congr fun r => entire_row e r S)
  have pos : 0 < m := by omega
  refine ⟨p, Classes.different test size, ?_, ?_⟩
  · intro S h
    rw [← counted e]
    exact Classes.resilient test pos S h
  · intro h k
    have bound := Classes.expense test pos h k
    rw [Fintype.card_fin] at bound
    exact bound

theorem loss_profile (e : n = d * (3*q)) (hd : 0 < d)
    (plan : (c = 1 ∧ q = 1) ∨ (c = 2 ∧ 2 ≤ q) ∨ (c = 3 ∧ 4 ≤ q ∧ 4 ∣ q)) :
    ∃ U : Submodule Bit (Word n), LossProfile U c d (3*q) := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨U,p⟩ := prescribed e hd plan
  exact ⟨U, upgrade e (by omega) p⟩

end
end TriplePeriod.RotationCount.Stride
