module

public import Lemma031.Core15

@[expose] public section

open Finset
namespace Stars15.Inverse

/-- A rank-four type contributes its multiplicity three extra times to its
    four sites. Round the individual bound before summing over those types. -/
theorem rank_round (s : Family) (w : Edge → ℕ) (k : ℕ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (cap : ∀ x : Site, (∑ p ∈ s with x ∈ p, w p) ≤ k)
    (few : (s.filter (fun p => p.card = 4)).card ≤ 9)
    (big : 3*k < ∑ p ∈ s, w p) :
    5*(∑ p ∈ s, w p) ≤ 15*k+9*((4*k-(∑ p ∈ s, w p))/3) := by
  have incidence (p : Edge) :
      (∑ q ∈ s, (p ∩ q).card * w q) ≤ p.card * k := by
    have bound := sum_le_sum (s := p) (fun x _ => cap x)
    simp only [sum_filter] at bound
    rw [sum_comm, sum_const, smul_eq_mul] at bound
    refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
    intro q _
    rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]
  have meeting (p : Edge) (hp : p ∈ s) (q : Edge) (hq : q ∈ s) :
      w q ≤ (p ∩ q).card * w q :=
    Nat.le_mul_of_pos_left _ (card_pos.mpr (hi p hp q hq))
  have rank (p : Edge) (hp : p ∈ s) : 4 ≤ p.card := by
    by_contra! small
    exact big.not_ge ((sum_le_sum (meeting p hp)).trans
      ((incidence p).trans (Nat.mul_le_mul_right k (show p.card ≤ 3 by omega))))
  let m := (4*k-(∑ p ∈ s, w p))/3
  have four (p : Edge) (hp : p ∈ s) (hr : p.card = 4) : w p ≤ m := by
    have term (q : Edge) (hq : q ∈ s) :
        w q + (if p = q then 3*w p else 0) ≤ (p ∩ q).card * w q := by
      by_cases he : p = q
      · subst q
        simp only [inter_self, hr, ite_true]
        omega
      · simpa [he] using meeting p hp q hq
    have bound := (sum_le_sum term).trans (incidence p)
    rw [sum_add_distrib, hr] at bound
    simp only [sum_ite_eq, ite_eq_left hp] at bound
    unfold m
    omega
  have pointwise (p : Edge) (hp : p ∈ s) :
      5*w p ≤ p.card*w p + (if p.card = 4 then m else 0) := by
    by_cases hr : p.card = 4
    · rw [ite_eq_left hr, hr]
      have := four p hp hr
      omega
    · rw [ite_eq_right hr, add_zero]
      exact Nat.mul_le_mul_right _ (by have := rank p hp; omega)
  have total := incidence univ
  simp only [univ_inter, card_univ, Fintype.card_fin, Site] at total
  have bound := sum_le_sum pointwise
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at bound
  exact bound.trans (Nat.add_le_add total (Nat.mul_le_mul_right m few))

end Stars15.Inverse
