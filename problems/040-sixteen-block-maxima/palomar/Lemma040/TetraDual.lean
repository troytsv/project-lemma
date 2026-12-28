module

public import Lemma040.TetraDefs

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false

theorem dual {A : Family} {w : Row → Nat} {D : Row} {c g : Nat}
    (h : Weighted 24 82 A w) (eq : fours A = seven) (u : fourWeight A w = 26)
    (z : (∑ E ∈ diags, w E) = 10) (d : D ∈ diags) (small : w D ≤ 3)
    (select : g = if c = 0 then 4 else 2) (p : Nat → Nat)
    (sum : (∑ i ∈ range 16, p i) = 12*g+1+2*c)
    (localPay : ∀ S ∈ A, 4*g+c+(if S ∈ diags then 1 else 0) ≤
      (∑ i ∈ S, p i) + (if S.card = 4 then g+c else 0) +
        (if S = D then 3*g+1 else 0)) : False := by
  have diagSum : (∑ S ∈ A, if S ∈ diags then w S else 0) = 10 := by
    rw [← sum_filter, diag_filter eq, z]
  have fourSum : (∑ S ∈ A, if S.card = 4 then (g+c)*w S else 0) = (g+c)*26 := by
    rw [← sum_filter, ← mul_sum]
    exact congrArg (fun n => (g+c)*n) u
  have spot : (∑ S ∈ A, if S = D then (3*g+1)*w S else 0) = (3*g+1)*w D := by
    rw [sum_ite_eq', ite_eq_left (of_diag eq d)]
  have bound : (4*g+c)*82 + 10 ≤ (12*g+1+2*c)*24 + (g+c)*26 + (3*g+1)*3 := by
    calc
      _ = ∑ S ∈ A, ((4*g+c)*w S + (if S ∈ diags then w S else 0)) := by
        rw [sum_add_distrib, ← mul_sum, h.total, diagSum]
      _ ≤ ∑ S ∈ A, ((∑ i ∈ S, p i)*w S + (if S.card = 4 then (g+c)*w S else 0) +
          (if S = D then (3*g+1)*w S else 0)) := by
        refine sum_le_sum fun S hs => ?_
        simpa only [Nat.add_mul, ite_mul, Nat.one_mul, Nat.zero_mul] using
          Nat.mul_le_mul_right (w S) (localPay S hs)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, fourSum, spot, ← sum]
        exact Nat.add_le_add (Nat.add_le_add_right (h.price_le p) _)
          (Nat.mul_le_mul_left _ small)
  -- The required surplus is 5g + 8c − 17, at least 3 or 1 respectively.
  by_cases hc : c = 0
  · rw [ite_eq_left hc] at select
    omega
  · rw [ite_eq_right hc] at select
    omega

end Capacity16.Tetra
