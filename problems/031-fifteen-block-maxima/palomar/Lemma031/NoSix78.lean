module

public import Lemma031.SixSlots78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

private theorem couple (s b c : ℝ) (k l : ℕ)
    (sn : 0 ≤ s) (bn : 0 ≤ b) (cn : 0 ≤ c) (u : k ≤ 3) (v : l ≤ 3) (e : 1 ≤ k) (f : 1 ≤ l)
    (p : 17+s ≤ 3*b+c) (q : 17+s ≤ 3*c+b)
    (small : (3-(k:ℝ))*b+(3-(l:ℝ))*c ≤ 8) :
    4 ≤ k+l ∧ (k+l ≤ 4 → 17+s ≤ b+c + ((3-(k:ℝ))*b+(3-(l:ℝ))*c)) := by
  have cases3 : k = 3 ∨ l = 3 := by
    by_contra! bad
    have e : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have f : (l:ℝ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
    linarith [mul_le_mul_of_nonneg_right e bn,mul_le_mul_of_nonneg_right f cn]
  constructor
  · omega
  intro le
  rcases cases3 with a|a
  · have : l = 1 := by omega
    norm_num [a,this]
    linarith
  · have : k = 1 := by omega
    norm_num [a,this]
    linarith

theorem no_six_empty (x : Site) (six : deg z.F x = 6) (void : load z.G z.w x = 0) : False := by
  let A := star z.F x
  have sub : A ⊆ z.F := filter_subset _ _
  obtain ⟨top,counts,rem⟩ := z.counts_six six void
  obtain ⟨p,hp,q,hq,ne,hit,u,hu,v,hv,dif,other⟩ := z.double_pairs six void
  obtain ⟨uq,hu'⟩ := mem_erase.mp hu
  obtain ⟨up,uA⟩ := mem_erase.mp hu'
  obtain ⟨vq,hv'⟩ := mem_erase.mp hv
  obtain ⟨vp,vA⟩ := mem_erase.mp hv'
  have add (f : Edge → ℝ) (nn : ∀ i ∈ A, 0 ≤ f i) :
      f p + f q + (f u + f v) ≤ ∑ i ∈ A, f i := by
    have ss : ({p,q,u,v} : Family) ⊆ A := by simp [insert_subset_iff, hp,hq,uA,vA,A]
    have c := sum_le_sum_of_subset_of_nonneg ss fun i hi _ => nn i hi
    rw [sum_insert (by simp [ne,up.symm,vp.symm]),sum_insert (by simp [uq.symm,vq.symm]),
      sum_pair dif,← add_assoc (f p)] at c
    exact c
  let fee := fun i => (3-(countAt A i:ℝ))*(17-z.w i)
  have zero (i : Edge) (hi : i ∈ A) : 0 ≤ fee i :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast top i hi)) (z.deficit i (sub hi))
  have cost : fee p + fee q + (fee u + fee v) ≤ 8 := le_trans (add fee zero) rem
  have balance := z.high_load x
  norm_num [six,void] at balance
  have small : ((17-z.w p)+(17-z.w q))+((17-z.w u)+(17-z.w v)) ≤ 24+z.slack x := by
    refine le_trans (add (fun i => 17-z.w i) (fun i hi => z.deficit i (sub hi))) ?_
    change z.D (star z.F x) ≤ _
    linarith
  have degree := add (fun i => (countAt A i:ℝ)) (fun i _ => Nat.cast_nonneg _)
  rw [← Nat.cast_sum] at degree
  change (∑ i ∈ A, countAt A i) = 8 at counts
  rw [counts] at degree
  have used : countAt A p + countAt A q + (countAt A u + countAt A v) ≤ 8 := by
    exact_mod_cast degree
  have charged (i j : Edge) (hi : i ∈ A) (hj : j ∈ A) (entry : 1 ≤ extra i j) :
      17+z.slack x ≤ 3*(17-z.w i)+(17-z.w j) := by
    have price := z.local_row hi hj
    have t := le_mul_of_one_le_left (z.hw j (z.in_s (sub hj)))
      (show (1:ℝ) ≤ extra i j by exact_mod_cast entry)
    unfold allowance at price
    linarith
  have one (i j : Edge) (hi : i ∈ A) (entry : 1 ≤ extra i j) : 1 ≤ countAt A j :=
    entry.trans (single_le_sum (f := fun k => extra k j) (fun k _ => Nat.zero_le _) hi)
  have rev : 1 ≤ extra q p := by rw [ef];exact hit
  have rev' : 1 ≤ extra v u := by rw [ef];exact other
  have cc := couple _ _ _ _ _ (z.slack_nonneg x) (z.deficit p (sub hp)) (z.deficit q (sub hq))
    (top p hp) (top q hq) (one _ _ hq rev) (one _ _ hp hit)
    (charged _ _ hp hq hit) (charged _ _ hq hp rev) (show fee p + fee q ≤ 8 by
      linarith [zero u uA,zero v vA])
  have dd := couple _ _ _ _ _ (z.slack_nonneg x) (z.deficit u (sub uA)) (z.deficit v (sub vA))
    (top u uA) (top v vA) (one _ _ vA rev') (one _ _ uA other)
    (charged _ _ uA vA other) (charged _ _ vA uA rev') (show fee u + fee v ≤ 8 by
      linarith [zero p hp,zero q hq])
  change 4 ≤ countAt A p+countAt A q ∧ (countAt A p+countAt A q ≤ 4 →
    17+z.slack x ≤ (17-z.w p)+(17-z.w q)+(fee p + fee q)) at cc
  change 4 ≤ countAt A u+countAt A v ∧ (countAt A u+countAt A v ≤ 4 →
    17+z.slack x ≤ (17-z.w u)+(17-z.w v)+(fee u + fee v)) at dd
  linarith only [small,cost,z.slack_nonneg x,cc.2 (by omega),dd.2 (by omega)]

theorem high_positive (small : z.D z.F < 41) (tight : ∀ i, load z.s z.w i = 78)
    (x : Site) : 0 < load z.G z.w x := by
  by_contra! lo
  have zero := le_antisymm lo (z.low x)
  have ge : 6 ≤ deg z.F x := by
    by_contra! bad
    linarith [z.cover_five x (by omega),z.slack_zero tight x]
  exact z.no_six_empty x (le_antisymm (z.six_upper small x) ge) zero

end Stars15.Frame78
