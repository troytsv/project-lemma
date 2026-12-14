module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

@[expose] public section

namespace DihedralSquare
open Finset

abbrev reduce (p : ℕ) : ZMod (p*p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p p) _

/-- The differences represented by a transversal cannot contain an entire nonzero
residue class of the cyclic square. We use the class 1 and sum its representatives. -/
theorem transversal_gap {p : ℕ} [NeZero p] (hp : 2 < p)
    {T : Type*} [Fintype T] (hc : Fintype.card T = p)
    (f : T → ZMod (p*p)) (hi : Function.Injective (fun t => reduce p (f t))) :
    ¬ (∀ d : ZMod (p*p), reduce p d = 1 → ∃ x y, f x - f y = d) := by
  classical
  intro hall
  let d (i : Fin p) : ZMod (p*p) := ((1+p*i.val : ℕ) : ZMod (p*p))
  have dr (i : Fin p) : reduce p (d i) = 1 := by simp [d]
  have db (i : Fin p) : 1+p*i.val < p*p := by
    have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt i.isLt)
    nlinarith
  have di : Function.Injective d := by
    intro i j h
    have hh := congrArg ZMod.val h
    change ((1+p*i.val : ℕ) : ZMod (p*p)).val = ((1+p*j.val : ℕ) : ZMod (p*p)).val at hh
    rw [ZMod.val_natCast_of_lt (db i), ZMod.val_natCast_of_lt (db j)] at hh
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by omega)
  choose x y he using fun i : Fin p => hall (d i) (dr i)
  have hr (i : Fin p) : reduce p (f (x i)) - reduce p (f (y i)) = 1 := by
    rw [← map_sub, he, dr]
  have hx : Function.Injective x := by
    intro i j h
    have hy : y i = y j := hi (by have hi' := hr i; have hj' := hr j; rw [h] at hi'; linear_combination hj' - hi')
    apply di
    rw [← he, ← he, h, hy]
  have hy : Function.Injective y := by
    intro i j h
    have hh : x i = x j := hi (by have hi' := hr i; have hj' := hr j; rw [h] at hi'; linear_combination hi' - hj')
    apply di
    rw [← he, ← he, h, hh]
  have card : Fintype.card (Fin p) = Fintype.card T := by simp [hc]
  let ex := Equiv.ofBijective x ((Fintype.bijective_iff_injective_and_card x).2 ⟨hx,card⟩)
  let ey := Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card y).2 ⟨hy,card⟩)
  have zero : (∑ i, d i) = 0 := by
    simp_rw [← he]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((ex.sum_comp f).trans (ey.sum_comp f).symm)
  have sum' : (∑ i : Fin p, (1+p*i.val)) * 2 = 2*p + p*(p*(p-1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 1+p*i), Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [sum_const,card_range, smul_eq_mul, mul_one]
    rw [add_mul, mul_assoc p, sum_range_id_mul_two]
    omega
  have hd : p*p ∣ 2*p+p*(p*(p-1)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [← sum', Nat.cast_mul, Nat.cast_sum]
    exact mul_eq_zero_of_left zero _
  have hd' : p*p ∣ 2*p := by
    rw [← mul_assoc p p] at hd
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).2 hd
  exact (Nat.not_dvd_of_pos_of_lt (by positivity) (by nlinarith)) hd'

end DihedralSquare
