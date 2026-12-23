module

public import Lemma031.Inc78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

noncomputable def fee (x : Site) (a : ℝ) (y : Site) : ℝ :=
  (freq z.F x y:ℝ) * load (star z.F x) z.w y - load (star z.F x) z.w y +
  load (star z.F x) (fun p => a-z.w p) y - 2*a*((freq z.F x y - 1:ℕ):ℝ)

theorem sum_fee (x : Site) (a : ℝ) :
    ∑ y ∈ univ.erase x, z.fee x a y =
      z.repeatCost (star z.F x) + 3*(∑ p ∈ star z.F x, (a-z.w p)) -
        2*a*(lost z.F x:ℝ) := by
  simp only [fee,lost,sum_sub_distrib,sum_add_distrib,← mul_sum,
    z.petals_sum,z.weighted_slots,← Nat.cast_sum]
  ring

private theorem fee_eq (x y : Site) (a : ℝ) (pos : 0 < freq z.F x y) :
    z.fee x a y = ((freq z.F x y:ℝ)-2) * (a*((freq z.F x y:ℝ)-1) -
      load (star z.F x) (fun p => a-z.w p) y) := by
  have e : load (star z.F x) (fun p => a-z.w p) y =
      a * (freq z.F x y:ℝ) - load (star z.F x) z.w y := by
    unfold load
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  unfold fee
  rw [Nat.cast_sub pos,Nat.cast_one,e]; ring

/-- A deficit of 35 can exceed twice 17. Only a triply occupied
position needs the half-unit correction per lost slot. -/
theorem fee_wide (x : Site) (top : z.D (star z.F x) ≤ 35) :
    67/2 * (lost z.F x : ℝ) ≤ z.repeatCost (star z.F x) + 3*z.D (star z.F x) := by
  have each (y : Site) : -1/2*((freq z.F x y - 1:ℕ):ℝ) ≤ z.fee x 17 y := by
    have lo : 0 ≤ load (star z.F x) (fun p => 17-z.w p) y :=
      sum_nonneg fun p hp => z.deficit p (mem_filter.mp (mem_filter.mp hp).1).1
    have hi : load (star z.F x) (fun p => 17-z.w p) y ≤ z.D (star z.F x) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun p hp _ => z.deficit p (mem_filter.mp hp).1
    by_cases zero : freq z.F x y = 0
    · have e : star (star z.F x) y = ∅ := card_eq_zero.mp zero
      simp [fee,zero,load,e]
    rw [z.fee_eq _ _ _ (by omega),Nat.cast_sub (by omega : 1 ≤ freq z.F x y),Nat.cast_one]
    rcases (show freq z.F x y = 1 ∨ freq z.F x y = 2 ∨ freq z.F x y = 3 ∨ 4 ≤ freq z.F x y
      by omega) with h|h|h|h
    · norm_num [h];linarith
    · norm_num [h]
    · norm_num [h];linarith
    have four : (4:ℝ) ≤ freq z.F x y := by exact_mod_cast h
    exact le_trans (by linarith : -1/2*((freq z.F x y:ℝ)-1) ≤ 0)
      (mul_nonneg (by linarith) (by linarith))
  have t := sum_le_sum (s := univ.erase x) (fun y _ => each y)
  rw [← mul_sum,← Nat.cast_sum,z.sum_fee] at t
  unfold D
  unfold lost at *
  linarith

noncomputable def allowance (x : Site) : ℝ := 17-z.slack x/3

theorem local_row {x : Site} {p q : Edge} (hp : p ∈ star z.F x) (hq : q ∈ star z.F x) :
    (extra p q:ℝ)*z.w q ≤ 3*(z.allowance x-z.w p) := by
  have c := single_le_sum (f := fun r => (extra p r:ℝ)*z.w r) (z.extra_nn p)
    (z.in_s (mem_filter.mp hq).1)
  unfold allowance
  linarith [z.charge_slack x p hp]

theorem adj_nn {x : Site} (p : Edge) (hp : p ∈ star z.F x) : 0 ≤ z.allowance x-z.w p := by
  have h := z.local_row hp hp
  simp [extra] at h
  linarith

theorem adj_sum (x : Site) (six : deg z.F x = 6) (void : load z.G z.w x = 0) :
    ∑ p ∈ star z.F x, (z.allowance x-z.w p) = 24-z.slack x := by
  have e := z.high_load x
  norm_num [six,void] at e
  unfold D at e
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,show (star z.F x).card = 6 from six] at e ⊢
  unfold allowance
  norm_num at e ⊢
  linarith

theorem clear_six (x : Site) (six : deg z.F x = 6) (void : load z.G z.w x = 0) :
    let R := z.fee x (z.allowance x)
    (∑ y ∈ univ.erase x, R y) ≤ 8-10*z.slack x/3 ∧
    (∀ y ∈ univ.erase x, 0 ≤ R y) ∧
    (∀ y ∈ univ.erase x, freq z.F x y ≤ 2) ∧ lost z.F x = 4 := by
  let a := z.allowance x
  let R := z.fee x a
  have total := z.adj_sum x six void
  have ann := sum_nonneg (s := star z.F x) fun p hp => z.adj_nn p hp
  rw [total] at ann
  have sl := z.slack_nonneg x
  have apos : 9 ≤ a := by unfold a allowance;linarith
  have each (y : Site) : 0 ≤ R y ∧ (3 ≤ freq z.F x y → 10 ≤ R y) := by
    have lo : 0 ≤ load (star z.F x) (fun p => a-z.w p) y :=
      sum_nonneg fun p hp => z.adj_nn p (mem_filter.mp hp).1
    have hi : load (star z.F x) (fun p => a-z.w p) y ≤ 24-z.slack x :=
      le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => z.adj_nn p hp) total.le
    by_cases zero : freq z.F x y = 0
    · have e : star (star z.F x) y = ∅ := card_eq_zero.mp zero
      simp [R,fee,zero,load,e]
    unfold R
    rw [z.fee_eq _ _ _ (by omega)]
    rcases (show freq z.F x y = 1 ∨ freq z.F x y = 2 ∨ 3 ≤ freq z.F x y by omega) with v|v|v
    · norm_num [v]; linarith
    · norm_num [v]
    have n : (3:ℝ) ≤ freq z.F x y := by exact_mod_cast v
    have h : 10 ≤ a*((freq z.F x y:ℝ)-1) - load (star z.F x) (fun p => a-z.w p) y := by
      have e : a = 17-z.slack x/3 := rfl
      linarith [mul_le_mul_of_nonneg_left n (show 0 ≤ a by linarith)]
    have e := mul_le_mul (show (1:ℝ) ≤ (freq z.F x y:ℝ)-2 by linarith) h
      (by norm_num) (by linarith)
    exact ⟨by linarith,fun _ => by linarith⟩
  have nn := fun y (_ : y ∈ univ.erase x) => (each y).1
  have low : (4:ℝ) ≤ lost z.F x := by
    exact_mod_cast (show 4 ≤ lost z.F x by have := z.min_lost x;omega)
  have cost := z.pay_slack x
  norm_num [six] at cost
  have eq := z.high_load x
  norm_num [six,void] at eq
  have re : ∑ y ∈ univ.erase x, R y ≤ 8-10*z.slack x/3 := by
    unfold R a
    rw [z.sum_fee,total]
    have step := mul_le_mul_of_nonneg_left low (show 0 ≤ z.allowance x by unfold a at apos;linarith)
    unfold allowance at *
    linarith [z.high_nonneg (star z.F x)]
  refine ⟨re,nn,?_,?_⟩
  · intro y hy
    by_contra! bad
    exact (show ¬(10:ℝ) ≤ 8-10*z.slack x/3 by linarith)
      (((each y).2 bad).trans ((single_le_sum (f := R) nn hy).trans re))
  have n := sum_nonneg (s := univ.erase x) nn
  unfold R a at n
  rw [z.sum_fee,total] at n
  by_contra bad
  have five : (5:ℝ) ≤ lost z.F x := by
    exact_mod_cast (show 5 ≤ lost z.F x by have := z.min_lost x;omega)
  have extra := mul_le_mul_of_nonneg_left five (show 0 ≤ z.allowance x by unfold a at apos;linarith)
  unfold allowance at *
  linarith [z.high_nonneg (star z.F x)]

end Stars15.Frame78
