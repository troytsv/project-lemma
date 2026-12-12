import Orbits019

open Finset
open scoped BigOperators

namespace Count019

private def options (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  univ ×ˢ (univ.erase 0)

private theorem mem_options {p : ℕ} [Fact p.Prime] {q : ZMod p × ZMod p} :
    q ∈ options p ↔ q.2 ≠ 0 := by
  simp [options]

private theorem card_options {p : ℕ} [Fact p.Prime] :
    (options p).card = p * (p - 1) := by
  simp [options, card_erase_of_mem]

private def act {p : ℕ} [Fact p.Prime] (i : Fin 4) (q : ZMod p × ZMod p) : Finset (ZMod p) :=
  (Orbits019.residueShape p i).image (Prime019.affine q.1 q.2)

private def mate {p : ℕ} (i : Fin 4) (q : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (q.1 + q.2 * (Orbits019.endpoint i : ZMod p), -q.2)

private def orbit (p : ℕ) [Fact p.Prime] (i : Fin 4) : Finset (Finset (ZMod p)) :=
  (options p).image (act i)

private theorem mem_orbit {p : ℕ} [Fact p.Prime] {i : Fin 4} {A : Finset (ZMod p)} :
    A ∈ orbit p i ↔ Prime019.HasAffineShape A (Orbits019.residueShape p i) := by
  constructor
  · intro h
    obtain ⟨⟨t, d⟩, hq, he⟩ := mem_image.mp h
    exact ⟨t, d, mem_options.mp hq, he.symm⟩
  · rintro ⟨t, d, hd, he⟩
    exact mem_image.mpr ⟨(t, d), mem_options.mpr hd, he.symm⟩

private theorem act_mate {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {i : Fin 4}
    (hi : i ≠ 0) (q : ZMod p × ZMod p) : act i (mate i q) = act i q := by
  have hs := ((Orbits019.stabilizer hp i (Orbits019.endpoint i : ZMod p) (-1)).mpr
    (Or.inr ⟨hi, rfl, rfl⟩)).2
  have h := congrArg (fun A : Finset (ZMod p) => A.image (Prime019.affine q.1 q.2)) hs
  simpa [act, mate, image_image, Prime019.affine_comp] using h.symm

private theorem act_eq {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {i : Fin 4}
    {x q : ZMod p × ZMod p} (hx : x.2 ≠ 0) (hq : q.2 ≠ 0) (he : act i x = act i q) :
    x = q ∨ i ≠ 0 ∧ x = mate i q := by
  let t := -(q.2⁻¹ * q.1) + q.2⁻¹ * x.1
  let d := q.2⁻¹ * x.2
  have hid : Prime019.affine (0 : ZMod p) 1 = id := by
    funext z
    simp [Prime019.affine]
  have h := congrArg (fun A : Finset (ZMod p) =>
    A.image (Prime019.affine (-(q.2⁻¹ * q.1)) q.2⁻¹)) he
  simp only [act, image_image, Prime019.affine_comp, neg_add_cancel, inv_mul_cancel₀ hq,
    hid, image_id] at h
  have hstab := (Orbits019.stabilizer hp i t d).mp ⟨mul_ne_zero (inv_ne_zero hq) hx, h.symm⟩
  have ht : q.1 + q.2 * t = x.1 := by
    dsimp [t]
    field_simp
    ring
  have hd : q.2 * d = x.2 := by
    dsimp [d]
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rcases hstab with ⟨ht0, hd1⟩ | ⟨hi, hte, hdn⟩
  · left
    rw [ht0, mul_zero, add_zero] at ht
    rw [hd1, mul_one] at hd
    exact Prod.ext ht.symm hd.symm
  · right
    rw [hte] at ht
    rw [hdn, mul_neg, mul_one] at hd
    exact ⟨hi, Prod.ext ht.symm hd.symm⟩

private theorem mate_ne {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {i : Fin 4}
    {q : ZMod p × ZMod p} (hq : q.2 ≠ 0) : mate i q ≠ q := by
  intro h
  have hneg : -q.2 = q.2 := congrArg Prod.snd h
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  exact (mul_ne_zero htwo hq) (by linear_combination -hneg)

private theorem card_fiber {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) {i : Fin 4}
    {A : Finset (ZMod p)} (hA : A ∈ orbit p i) :
    ((options p).filter fun q => act i q = A).card = if i = 0 then 1 else 2 := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
  have hq' := mem_options.mp hq
  have hmem (x : ZMod p × ZMod p) :
      x ∈ (options p).filter (fun q' => act i q' = act i q) ↔
        x = q ∨ i ≠ 0 ∧ x = mate i q := by
    constructor
    · intro hx
      obtain ⟨hx', he⟩ := mem_filter.mp hx
      exact act_eq hp (mem_options.mp hx') hq' he
    · rintro (rfl | ⟨hi, rfl⟩)
      · exact mem_filter.mpr ⟨hq, rfl⟩
      · exact mem_filter.mpr ⟨mem_options.mpr (neg_ne_zero.mpr hq'), act_mate hp hi q⟩
  by_cases hi : i = 0
  · have hset : (options p).filter (fun x => act i x = act i q) = {q} := by
      ext x
      rw [hmem x]
      simp [hi]
    rw [hset, ite_eq_left hi, card_singleton]
  · have hset : (options p).filter (fun x => act i x = act i q) = {mate i q, q} := by
      ext x
      rw [hmem x]
      simp [hi, or_comm]
    rw [hset, ite_eq_right hi, card_pair (mate_ne hp hq')]

private theorem card_orbit {p : ℕ} [Fact p.Prime] (hp : 29 ≤ p) (i : Fin 4) :
    (if i = 0 then 1 else 2) * (orbit p i).card = p * (p - 1) := by
  have hcount := card_eq_sum_card_image (act (p := p) i) (options p)
  change (options p).card = ∑ A ∈ orbit p i, ((options p).filter fun q => act i q = A).card
    at hcount
  calc
    _ = ∑ _A ∈ orbit p i, (if i = 0 then 1 else 2 : ℕ) := by
      simp [Nat.mul_comm]
    _ = ∑ A ∈ orbit p i, ((options p).filter fun q => act i q = A).card :=
      sum_congr rfl fun _ hA => (card_fiber hp hA).symm
    _ = p * (p - 1) := hcount.symm.trans card_options

/-- The number of labelled field subsets in the four affine types. -/
theorem mass {p : ℕ} [Fact p.Prime] (hp : 71 ≤ p) (S : Finset (Finset (ZMod p)))
    (hS : ∀ A, A ∈ S ↔ ∃ i : Fin 4, Prime019.HasAffineShape A (Orbits019.residueShape p i)) :
    S.card = 5 * p * (p - 1) / 2 := by
  have h29 : 29 ≤ p := by omega
  have hcover : S = (univ : Finset (Fin 4)).biUnion (orbit p) := by
    ext A
    simp [hS, mem_orbit]
  have hdisj : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (orbit p) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (Orbits019.unique_shape h29 (mem_orbit.mp hi) (mem_orbit.mp hj))
  have hcard : S.card = (orbit p 0).card + (orbit p 1).card + (orbit p 2).card + (orbit p 3).card := by
    rw [hcover, card_biUnion hdisj]
    simp [Fin.sum_univ_succ, add_assoc]
  have h₀ := card_orbit (p := p) h29 0
  have h₁ := card_orbit (p := p) h29 1
  have h₂ := card_orbit (p := p) h29 2
  have h₃ := card_orbit (p := p) h29 3
  simp at h₀ h₁ h₂ h₃
  rw [Nat.mul_assoc]
  omega

#print axioms mass

end Count019
