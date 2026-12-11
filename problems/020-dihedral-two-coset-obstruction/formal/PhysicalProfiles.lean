import ParityProbe
import OneOverlapCenter020

namespace OneOverlap020

open Finset Two020 AddMonoidAlgebra

def profileConvolution {p : ℕ} [NeZero p] (α β : ZMod p → ℕ) (j : ZMod p) : ℕ :=
  ∑ i, α i * β (j - i)

structure AdmissibleProfiles {p : ℕ} [Fact p.Prime] (a b : ℕ) (α β : ZMod p → ℕ) : Prop where
  alpha_mass : (∑ i, α i) = a
  beta_mass : (∑ i, β i) = b
  alpha_bound : ∀ i, α i ≤ p
  beta_bound : ∀ i, β i ≤ p
  alpha_symmetric : ∀ i, α (-i) = α i
  beta_symmetric : ∀ i, β (-i) = β i
  alpha_zero_mod_two : α 0 % 2 = a % 2
  beta_zero_mod_two : β 0 % 2 = b % 2
  mixed : ∀ j, profileConvolution α β j = p + (if j = 0 then 1 else 0)
  rotation_parity : ∀ j, 2 * (p - if j = 0 then 1 else 0) +
        (if j = 0 then a + b + 1 else 0) ≤
      profileConvolution α α j + profileConvolution β β j + α (j / 2) + β (j / 2)

private theorem projected_cross_count {p : ℕ} [Fact p.Prime] (A B : Finset (G p))
    (hc : indicator A * indicator B = total + 1) (j : ZMod p) :
    profileConvolution (profile A) (profile B) j = p + (if j = 0 then 1 else 0) := by
  classical
  let U := (A ×ˢ B).filter (fun xy => q p (xy.1 + xy.2) = j)
  have hUprofile : U.card = profileConvolution (profile A) (profile B) j := by
    have hm : (↑U : Set (G p × G p)).MapsTo (fun xy => q p xy.1)
        (↑(univ : Finset (ZMod p))) := fun _ _ => mem_univ _
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro i _hi
    rw [profile, profile, ← card_product]
    congr 1
    ext xy
    simp only [U, mem_filter, mem_product, mem_fiber, map_add]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,hadd⟩,hfirst⟩
      refine ⟨⟨hx,hfirst⟩,hy,?_⟩
      rw [← hfirst, ← hadd]
      abel
    · rintro ⟨⟨hx,hfirst⟩,hy,hsecond⟩
      refine ⟨⟨⟨hx,hy⟩,?_⟩,hfirst⟩
      rw [hfirst,hsecond]
      abel
  have hexact : ∀ d : G p, ((A ×ˢ B).filter (fun xy => xy.1 + xy.2 = d)).card =
      if d = 0 then 2 else 1 := by
    apply (indicator_product_iff_representation_counts A B 0).mp
    simpa only [one_def] using hc
  have hUactual : U.card = ∑ d ∈ residue j, (if d = 0 then (2 : ℕ) else 1) := by
    have hm : (↑U : Set (G p × G p)).MapsTo (fun xy => xy.1 + xy.2) ↑(residue j) :=
      fun _ h => mem_fiber.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro d hd
    rw [← hexact d]
    congr 1
    ext xy
    simp only [U, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact (mem_fiber.mp hd).2⟩, h.2⟩⟩
  rw [← hUprofile, hUactual]
  have hones : (residue j).filter (fun d => d = 0) = if j = 0 then {0} else ∅ := by
    ext d
    by_cases hd : d = 0
    · subst d
      by_cases hj : j = 0 <;> simp [residue, hj, eq_comm]
    · by_cases hj : j = 0 <;> simp [hd, hj]
  have hs : (∑ d ∈ residue j, (if d = 0 then (1 : ℕ) else 0)) = if j = 0 then 1 else 0 := by
    rw [← sum_filter, sum_const, hones]
    by_cases hj : j = 0 <;> simp [hj]
  calc
    (∑ d ∈ residue j, (if d = 0 then (2 : ℕ) else 1)) =
        ∑ d ∈ residue j, (1 + if d = 0 then (1 : ℕ) else 0) := by
      apply sum_congr rfl
      intro d _hd
      split <;> rfl
    _ = _ := by
      have hcard : (residue j).card = p := row_card j
      rw [sum_add_distrib, hs, sum_const, nsmul_eq_mul, mul_one, hcard]
      simp

theorem profiles_of_centered_basis {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (A B : Finset (G p)) (ha : ∀ x ∈ A, -x ∈ A) (hb : ∀ x ∈ B, -x ∈ B)
    (hsize : Odd (A.card + B.card)) (rot : Rot A B)
    (hc : indicator A * indicator B = total + 1) :
    AdmissibleProfiles A.card B.card (profile A) (profile B) := by
  have hnd : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have htwo : (2 : ZMod p) ≠ 0 := (ZMod.isUnit_prime_of_not_dvd Nat.prime_two hnd).ne_zero
  have bound (S : Finset (G p)) (i : ZMod p) : profile S i ≤ p := by
    have hsub : fiber S i ⊆ (fiber univ i : Finset (G p)) :=
      fun x hx => mem_fiber.mpr ⟨mem_univ x, (mem_fiber.mp hx).2⟩
    exact (card_le_card hsub).trans_eq (row_card i)
  have hzero := zero_mem_union_of_odd_total hnd A B ha hb hsize
  exact ⟨sum_rows A, sum_rows B, bound A, bound B, symmetric_profile A ha,
    symmetric_profile B hb, profile_zero_card_mod_two (neg_fixed_eq_zero hnd) A ha,
    profile_zero_card_mod_two (neg_fixed_eq_zero hnd) B hb, projected_cross_count A B hc,
    centered_rotation_profile_parity htwo A B ha hb rot hzero⟩

theorem profiles_of_physical_one_overlap {p a b : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hsize : Odd (a + b)) (hproduct : a * b = p * p + 1)
    (S : Finset (DihedralGroup (p * p))) (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹ = g)
    (split : ((BasisSpan014.rotations S).card = a ∧ (BasisSpan014.reflections S).card = b) ∨
      ((BasisSpan014.rotations S).card = b ∧ (BasisSpan014.reflections S).card = a)) :
    ∃ α β : ZMod p → ℕ, AdmissibleProfiles a b α β := by
  classical
  have hprod : (BasisSpan014.rotations S).card * (BasisSpan014.reflections S).card =
      p * p + 1 := by
    rcases split with ⟨hr,hf⟩ | ⟨hr,hf⟩
    · simpa only [hr,hf] using hproduct
    · simpa only [hr,hf,mul_comm b a] using hproduct
  obtain ⟨v,w,hsyma,hsymb,hrot,hcross⟩ := center_physical_one_overlap (hodd.mul hodd) cover hprod
  let A := translate v (BasisSpan014.rotations S)
  let B := translate w (BasisSpan014.reflections S)
  have hA : A.card = (BasisSpan014.rotations S).card := card_map _
  have hB : B.card = (BasisSpan014.reflections S).card := card_map _
  have ha : ∀ x ∈ A, -x ∈ A := fun x => (hsyma x).mp
  have hb : ∀ x ∈ B, -x ∈ B := fun x => (hsymb x).mp
  rcases split with ⟨hr,hf⟩ | ⟨hr,hf⟩
  · have ha' := hA.trans hr
    have hb' := hB.trans hf
    have hs : Odd (A.card + B.card) := by simpa only [ha',hb'] using hsize
    refine ⟨profile A,profile B,?_⟩
    simpa only [ha',hb'] using profiles_of_centered_basis hodd A B ha hb hs hrot hcross
  · have ha' := hA.trans hr
    have hb' := hB.trans hf
    have hs : Odd (B.card + A.card) := by simpa only [ha',hb'] using hsize
    have hrot' : Rot B A := fun z => (hrot z).symm
    have hcross' : indicator B * indicator A = total + 1 :=
      (mul_comm _ _).trans hcross
    refine ⟨profile B,profile A,?_⟩
    simpa only [ha',hb'] using profiles_of_centered_basis hodd B A hb ha hs hrot' hcross'

theorem sharp_one_overlap_profiles (p s : ℕ) (prime : p.Prime) (hs : 1 ≤ s)
    (hp : p = s * (s + 1) + 1) (S : Finset (DihedralGroup (p * p)))
    (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹ = g)
    (split : ((BasisSpan014.rotations S).card = p - s ∧
        (BasisSpan014.reflections S).card = p + s + 1) ∨
      ((BasisSpan014.rotations S).card = p + s + 1 ∧
        (BasisSpan014.reflections S).card = p - s)) :
    letI : Fact p.Prime := ⟨prime⟩
    ∃ α β : ZMod p → ℕ, AdmissibleProfiles (p - s) (p + s + 1) α β := by
  let _ : Fact p.Prime := ⟨prime⟩
  have hbig : 2 < p := by nlinarith
  have hps : s ≤ p := by nlinarith
  have hadd : p - s + s = p := Nat.sub_add_cancel hps
  have hsize : Odd (p - s + (p + s + 1)) := ⟨p, by omega⟩
  have hrew : (p - s) * (p + s + 1) + s * (p + s + 1) = p * (p + s + 1) := by
    rw [← add_mul, hadd]
  have hprod : (p - s) * (p + s + 1) = p * p + 1 := by nlinarith
  exact profiles_of_physical_one_overlap (prime.odd_of_ne_two hbig.ne') hsize hprod S cover split

#print axioms sharp_one_overlap_profiles

end OneOverlap020
