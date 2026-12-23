module

public import Lemma030.PrimeStep
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
The exceptional arithmetic candidate p=193 would require a set of 33
points with all nonzero differences in one doubling orbit of length 96.
A dilate disjoint on differences would then give 33² distinct sums.
-/

namespace Reflection
open Finset

local instance palomarPrime193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩

private lemma order_two : orderOf (2 : ZMod 193) = 96 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro p hp hd
  have hh := hp.dvd_mul.mp (show p ∣ 2^5*3 from hd)
  rcases hh with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    subst p
    decide
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    subst p
    decide

private lemma orbit193 (S : Finset (ZMod 193)) (hc : S.card = 96)
    (h0 : ∀ d ∈ S, d ≠ 0) (hs : ∀ d ∈ S, 2*d ∈ S) :
    ∀ t ∈ S, 5*t ∉ S := by
  intro t ht ht'
  have ht0 := h0 t ht
  let q := fun i : ℕ => (2 : ZMod 193)^i*t
  have hq : ∀ i, q i ∈ S := by
    intro i
    induction i with
    | zero => simpa [q] using ht
    | succ i ih =>
      change 2^(i+1)*t ∈ S
      rw [pow_succ',mul_assoc]
      exact hs _ ih
  have hi : Set.InjOn q ↑(range 96) := by
    intro i hi j hj he
    have hi' : i < orderOf (2 : ZMod 193) := by rw [order_two]; exact mem_range.mp hi
    have hj' : j < orderOf (2 : ZMod 193) := by rw [order_two]; exact mem_range.mp hj
    exact pow_injOn_Iio_orderOf hi' hj' (mul_right_cancel₀ ht0 he)
  have ha : (range 96).image q = S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hq i))
    rw [card_image_of_injOn hi,card_range,hc]
  obtain ⟨i,_,he⟩ := mem_image.mp (ha.symm ▸ ht' : 5*t ∈ (range 96).image q)
  have he' : (2 : ZMod 193)^i = 5 := mul_right_cancel₀ ht0 he
  have hc' : (5 : ZMod 193)^96 ≠ 1 := by decide
  apply hc'
  rw [← he',pow_right_comm,show (2 : ZMod 193)^96 = 1 by decide,one_pow]

theorem impossible193 {B : Finset (ZMod 193)} (hn : B.card = 33)
    (hc : (D B).card = 96) (hs : ∀ d ∈ D B, 2*d ∈ D B) : False := by
  have ht := orbit193 (D B) hc (fun _ hd => (mem_D.mp hd).1) hs
  let w := fun q : ZMod 193 × ZMod 193 => q.1+5*q.2
  have hi : Set.InjOn w ↑(B ×ˢ B) := by
    rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change a+5*b = x+5*y at he
    by_cases hh : b = y
    · subst y
      exact Prod.ext (add_right_cancel he) rfl
    have hd : b-y ∈ D B := mem_erase.mpr
      ⟨sub_ne_zero.mpr hh,mem_image.mpr ⟨(y,b),mem_product.mpr ⟨hy,hb⟩,rfl⟩⟩
    have h5 : (5 : ZMod 193) ≠ 0 := by decide
    have hh' : x-a = 5*(b-y) := by
      rw [mul_sub]
      rw [sub_eq_iff_eq_add]
      calc
        x = x+5*y-5*y := by abel
        _ = _ := by rw [← he]; abel
    exact False.elim (ht _ hd (mem_erase.mpr
      ⟨mul_ne_zero h5 (sub_ne_zero.mpr hh),mem_image.mpr
        ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,hh'⟩⟩))
  have hu := p_card ((B ×ˢ B).image w)
  rw [card_image_of_injOn hi,card_product,hn] at hu
  omega

end Reflection
