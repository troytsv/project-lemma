module

public import Lemma039.LatinBTEntries

@[expose] public section

open Finset
noncomputable section
namespace LatinBetween

variable {k n : ℕ}

def faithful (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n))
    (i : Fin k) (u w : Fin n) : Prop :=
  (a i u < a i w ∧ P i u < P i w) ∨ (a i w < a i u ∧ P i w < P i u)

def fault (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n))
    (i : Fin k) (u w : Fin n) : ℝ :=
  if (a i u < a i w ∧ P i u < P i w) ∨ (a i w < a i u ∧ P i w < P i u) then 0 else 1

/-- Every raw tie counts, including a comparison to oneself. -/
def badCount (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n)) (u w : Fin n) :=
  ∑ i, fault a P i u w

def between (P : Fin k → Equiv.Perm (Fin n)) (i : Fin k) (u v w : Fin n) : ℝ :=
  if (P i u < P i w ∧ P i w < P i v) ∨ (P i v < P i w ∧ P i w < P i u) then 1 else 0

def strictHits (P : Fin k → Equiv.Perm (Fin n)) (u v w : Fin n) :=
  ∑ i, between P i u v w

theorem faithful_eq (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n))
    (i : Fin k) (u v w : Fin n) (h : faithful a P i u w) (g : faithful a P i v w) :
    between P i u v w = compareHalf (a i u) (a i v) (a i w) := by
  rcases h with ⟨h,r⟩ | ⟨h,r⟩ <;> rcases g with ⟨g,s⟩ | ⟨g,s⟩ <;>
    simp [compareHalf, between, h, g, r, s, h.ne, h.ne', g.ne, g.ne',
      not_lt_of_ge h.le, not_lt_of_ge g.le, not_lt_of_ge r.le, not_lt_of_ge s.le]

theorem compare_error (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n))
    (i : Fin k) (u v w : Fin n) :
    |between P i u v w - compareHalf (a i u) (a i v) (a i w)| ≤
      fault a P i u w + fault a P i v w := by
  have unit : |between P i u v w - compareHalf (a i u) (a i v) (a i w)| ≤ 1 := by
    unfold between compareHalf
    split_ifs <;> norm_num
  by_cases h : faithful a P i u w
  · by_cases g : faithful a P i v w
    · rw [faithful_eq a P i u v w h g, sub_self, abs_zero]
      unfold fault
      split_ifs <;> norm_num
    · unfold faithful at h g
      rw [fault,ite_eq_left h,fault,ite_eq_right g,zero_add]
      exact unit
  · unfold faithful at h
    refine unit.trans ?_
    rw [fault,ite_eq_right h,fault]
    split <;> norm_num

theorem hits_error (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n))
    (u v w : Fin n) :
    |strictHits P u v w - hits a u v w| ≤ badCount a P u w + badCount a P v w := by
  rw [strictHits,hits,badCount,badCount,← sum_sub_distrib,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => compare_error a P i u v w)

theorem hits_square (a : Fin k → Fin n → ℝ) (P : Fin k → Equiv.Perm (Fin n))
    (u v w : Fin n) : (3*strictHits P u v w - k)^2 ≤
      2*(3*hits a u v w - k)^2 + 36*(badCount a P u w)^2 + 36*(badCount a P v w)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hits_error a P u v w) 2
  rw [sq_abs] at h
  linarith only [h, sq_nonneg (badCount a P u w - badCount a P v w),
    sq_nonneg ((3*hits a u v w - k) - 3*(strictHits P u v w - hits a u v w))]

end LatinBetween
end
