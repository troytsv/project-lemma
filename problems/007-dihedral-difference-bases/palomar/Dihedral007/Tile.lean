module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DihedralTile

open Finset Polynomial
open scoped BigOperators
noncomputable section

private def mask {p : ℕ} (A : Finset (ZMod (p*p))) : ℚ[X] :=
  ∑ a ∈ A, X ^ a.val

private theorem mask_coeff {p : ℕ} [Fact p.Prime] (A : Finset (ZMod (p*p))) {n : ℕ}
    (hn : n < p*p) : (mask A).coeff n = if (n : ZMod (p*p)) ∈ A then 1 else 0 := by
  let _ : NeZero (p*p) := ⟨by have := (Fact.out : p.Prime).pos; positivity⟩
  classical
  have hiff (a : ZMod (p*p)) : n = a.val ↔ a = (n : ZMod (p*p)) := by
    constructor
    · intro h
      apply ZMod.val_injective (p*p)
      rw [ZMod.val_natCast_of_lt hn]
      exact h.symm
    · rintro rfl
      exact (ZMod.val_natCast_of_lt hn).symm
  simp only [mask, finsetSum_coeff, coeff_X_pow, hiff]
  by_cases h : (n : ZMod (p*p)) ∈ A
  · rw [ite_eq_left h, sum_eq_single_of_mem _ h]
    · simp
    · intro b _ hb; simp [hb]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro b hb
    have h' : b ≠ (n : ZMod (p*p)) := by rintro rfl; contradiction
    simp [h']

private theorem tile_cyclotomic_dvd {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod (p*p)))
    (ht : Function.Bijective (fun x : (↥A × ↥B) =>
      (x.1 : ZMod (p*p)) + (x.2 : ZMod (p*p)))) :
    cyclotomic (p^2) ℚ ∣ mask A ∨ cyclotomic (p^2) ℚ ∣ mask B := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpos : 0 < p*p := Nat.mul_pos hp.pos hp.pos
  let _ : NeZero (p*p) := ⟨hpos.ne'⟩
  let P := cyclotomic (p^2) ℚ
  let _ : Fact (Irreducible P) := ⟨cyclotomic.irreducible_rat (pow_pos hp.pos _)⟩
  let z : AdjoinRoot P := AdjoinRoot.root P
  have hz : z^(p*p) = 1 := by
    have h : AdjoinRoot.mk P (X^(p*p) - 1) = 0 := AdjoinRoot.mk_eq_zero.mpr (by
      change cyclotomic (p^2) ℚ ∣ X^(p*p) - 1
      rw [← pow_two p]
      exact cyclotomic.dvd_X_pow_sub_one (p^2) ℚ)
    simpa [map_sub, map_pow, AdjoinRoot.mk_X, z, sub_eq_zero] using h
  have hz1 : z ≠ 1 := by
    intro e
    have h : AdjoinRoot.mk P (X - 1) = 0 := by simp [map_sub, AdjoinRoot.mk_X, ← show z = AdjoinRoot.root P from rfl, e]
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp h
    have hq0 : q ≠ 0 := by
      rintro rfl
      have hneq : (X - (1 : ℚ[X])) ≠ 0 := by simpa only [map_one] using (X_sub_C_ne_zero (1 : ℚ))
      exact hneq (by simpa only [mul_zero] using hq)
    have hn := congrArg natDegree hq
    rw [natDegree_mul (cyclotomic_ne_zero _ _) hq0, natDegree_cyclotomic,
      Nat.totient_prime_pow_succ hp 1] at hn
    have hdegree : (X - (1 : ℚ[X])).natDegree = 1 := by
      simpa only [map_one] using (natDegree_X_sub_C (1 : ℚ))
    rw [hdegree, pow_one] at hn
    have hp2 := hp.two_le
    have : 2 ≤ p * (p - 1) := Nat.le_trans hp2 (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hsum : (∑ x : ZMod (p*p), z^x.val) = 0 := by
    rw [← (ZMod.finEquiv (p*p)).toEquiv.sum_comp (fun x : ZMod (p*p) => z^x.val)]
    have heq (m : ℕ) [NeZero m] (i : Fin m) :
        ((ZMod.finEquiv m).toEquiv i).val = i.val := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ _ => rfl
    simp only [heq, Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp ((geom_sum_mul z (p*p)).trans (sub_eq_zero.mpr hz))).resolve_right
      (sub_ne_zero.mpr hz1)
  have hzadd (a b : ZMod (p*p)) : z^a.val * z^b.val = z^(a+b).val := by
    rw [← pow_add, ZMod.val_add]
    have hn := Nat.mod_add_div (a.val+b.val) (p*p)
    calc
      z^(a.val+b.val) = z^((a.val+b.val)%(p*p) + (p*p) * ((a.val+b.val)/(p*p))) :=
        congrArg (z ^ ·) hn.symm
      _ = _ := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  have hprod : (AdjoinRoot.mk P (mask A)) * (AdjoinRoot.mk P (mask B)) = 0 := by
    simp only [mask, map_sum, map_pow, AdjoinRoot.mk_X, ← show z = AdjoinRoot.root P from rfl]
    rw [← sum_attach A, ← sum_attach B, sum_mul]
    simp_rw [mul_sum]
    simp only [attach_eq_univ]
    let f (x : ↥A × ↥B) := z^(x.1 : ZMod (p*p)).val * z^(x.2 : ZMod (p*p)).val
    calc
      (∑ x : ↥A, ∑ y : ↥B, f (x,y)) = ∑ x, f x := (Fintype.sum_prod_type f).symm
      _ = 0 := by
        simpa only [hsum] using Fintype.sum_equiv (Equiv.ofBijective _ ht) f
          (fun x : ZMod (p*p) => z^x.val) (fun x => hzadd x.1 x.2)
  simpa only [AdjoinRoot.mk_eq_zero] using mul_eq_zero.mp hprod

private theorem coset_of_cyclotomic_dvd {p : ℕ} [Fact p.Prime] (A : Finset (ZMod (p*p)))
    (hA : A.card = p) (h : cyclotomic (p^2) ℚ ∣ mask A) :
    ∀ a∈A, ∀ b∈A, a.val % p = b.val % p := by
  classical
  have hp := (Fact.out : p.Prime)
  let _ : NeZero (p*p) := ⟨(Nat.mul_pos hp.pos hp.pos).ne'⟩
  obtain ⟨q, hq⟩ := h
  obtain ⟨a, ha⟩ := card_pos.mp (hA ▸ hp.pos)
  have hca : (mask A).coeff a.val = 1 := by
    simp [mask_coeff A (ZMod.val_lt a), ha]
  have hq0 : q ≠ 0 := by
    intro e
    rw [e, mul_zero] at hq
    simp [hq] at hca
  have hdeg : (mask A).natDegree ≤ p*p-1 := by
    apply natDegree_sum_le_of_forall_le
    intro b _
    rw [natDegree_X_pow]
    have := ZMod.val_lt b
    omega
  rw [hq, natDegree_mul (cyclotomic_ne_zero _ _) hq0, natDegree_cyclotomic,
    Nat.totient_prime_pow_succ hp 1, pow_one] at hdeg
  have hqdeg : q.natDegree < p := by
    have hps : p * (p-1) + p = p*p := by
      calc
        p*(p-1) + p = p * (p-1+1) := (Nat.mul_succ p (p-1)).symm
        _ = p*p := congrArg (p*·) (Nat.sub_add_cancel hp.one_le)
    have := Nat.mul_pos hp.pos hp.pos
    omega
  have hcoeff (r j : ℕ) (hr : r < p) (hj : j < p) :
      (mask A).coeff (r+p*j) = q.coeff r := by
    rw [hq, cyclotomic_prime_pow_eq_geom_sum (n := 1) hp, sum_mul]
    simp only [pow_one, finsetSum_coeff]
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · rw [← pow_mul, coeff_X_pow_mul]
    · intro k hk hkj
      rw [← pow_mul, coeff_X_pow_mul']
      rcases lt_or_gt_of_ne hkj with hkj | hjk
      · have hh : p*k + p ≤ p*j := by
          simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hkj)
        rw [ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      · have hh : p*j + p ≤ p*k := by
          simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hjk)
        rw [ite_eq_right (by omega)]
  let r := a.val % p
  have hr : r < p := Nat.mod_lt _ hp.pos
  have ha' : a.val / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (ZMod.val_lt a)
  have hc : q.coeff r = 1 := by
    rw [← hcoeff r (a.val / p) hr ha', show r+p*(a.val/p) = a.val from Nat.mod_add_div _ _, hca]
  let f : ℕ → ZMod (p*p) := fun j => (r+p*j : ℕ)
  have hval (j : ℕ) (hj : j < p) : (f j).val = r+p*j := by
    apply ZMod.val_natCast_of_lt
    have hh := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hj)
    rw [Nat.mul_succ] at hh
    omega
  have hsub : (range p).image f ⊆ A := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    have hj' := mem_range.mp hj
    have hv := hval j hj'
    have h' := hcoeff r j hr hj'
    rw [hc, ← hv, mask_coeff A (ZMod.val_lt (f j)), ZMod.natCast_zmod_val] at h'
    by_contra hn
    simp [hn] at h'
  have hcard : ((range p).image f).card = p := by
    rw [card_image_of_injOn, card_range]
    intro j hj k hk h
    have he := congrArg ZMod.val h
    rw [hval j (mem_range.mp hj), hval k (mem_range.mp hk), Nat.add_left_cancel_iff,
        Nat.mul_left_cancel_iff hp.pos] at he
    exact he
  have heq : (range p).image f = A := eq_of_subset_of_card_le hsub (by omega)
  have hmem (b : ZMod (p*p)) (hb : b ∈ A) : b.val % p = r := by
    rw [← heq] at hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [hval j (mem_range.mp hj), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  intro x hx y hy
  exact (hmem x hx).trans (hmem y hy).symm

theorem tile_coset {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod (p*p)))
    (hA : A.card = p) (hB : B.card = p)
    (ht : Function.Bijective (fun x : (↥A × ↥B) =>
      (x.1 : ZMod (p*p)) + (x.2 : ZMod (p*p)))) :
    (∀ a∈A, ∀ b∈A, a.val % p = b.val % p) ∨ (∀ a∈B, ∀ b∈B, a.val % p = b.val % p) :=
  (tile_cyclotomic_dvd A B ht).imp (coset_of_cyclotomic_dvd A hA) (coset_of_cyclotomic_dvd B hB)



end
end DihedralTile
