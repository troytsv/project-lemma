module

public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Weighted
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

theorem upper (h : Weighted k v A w) :
    fourWeight A w ≤ (fours A).card * ((4*k - v)/3) := by
  calc
    _ ≤ ∑ _F ∈ fours A, (4*k - v)/3 := by
      refine sum_le_sum fun F f => ?_
      exact h.weight_le (mem_filter.mp f).1 (mem_filter.mp f).2
    _ = _ := sum_const_nat fun _ _ => rfl

theorem seven (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (test : 6*((4*k - v)/3) < 5*v - 16*k) : 7 ≤ (fours A).card := by
  by_contra few
  have low := h.lower k3 large
  have up := h.upper.trans (Nat.mul_le_mul_right _ (show (fours A).card ≤ 6 by omega))
  omega

/-- On the upper range this is an exact test for the strict counting gap.
    Its failure alone makes no assertion about how many types occur. -/
theorem geometry_test (k v : Nat) (geo : 24*k ≤ 7*v) :
    6*((4*k - v)/3) < 5*v - 16*k ↔ ¬ (7*v = 24*k ∧ 21 ∣ k) := by
  constructor
  · rintro strict ⟨eq,r,d⟩
    omega
  · intro excl
    by_contra gap
    have eq : 7*v = 24*k := by omega
    have triple : 4*k = 21*((4*k - v)/3) := by omega
    exact excl ⟨eq,k - 5*((4*k - v)/3),by omega⟩

theorem geometry (h : Weighted k v A w) (k3 : 3 ≤ k) (geo : 24*k ≤ 7*v)
    (ex : ¬ (7*v = 24*k ∧ 21 ∣ k)) : 7 ≤ (fours A).card :=
  h.seven k3 (by omega) ((geometry_test k v geo).mpr ex)

theorem literal_test (k v : Nat)
    (pair : k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137) :
    3 ≤ k ∧ 41*k ≤ 12*v ∧ 6*((4*k - v)/3) < 5*v - 16*k := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem literal (h : Weighted k v A w)
    (pair : k = 19 ∧ v = 65 ∨ k = 24 ∧ v = 82 ∨ k = 40 ∧ v = 137) :
    7 ≤ (fours A).card := by
  obtain ⟨k3,large,test⟩ := literal_test k v pair
  exact h.seven k3 large test

end Capacity16.Weighted
