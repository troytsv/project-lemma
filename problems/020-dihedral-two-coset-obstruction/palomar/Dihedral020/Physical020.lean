module

public import Dihedral020.Core020
public import Dihedral020.BasisSpan014

@[expose] public section

namespace Two020
open Finset DihedralGroup

private theorem unit_of_q_ne_zero {p : ℕ} [Fact p.Prime] {x : G p}
    (hx : q p x ≠ 0) : IsUnit x := by
  have prime : p.Prime := Fact.out
  have hdiv : ¬ p ∣ x.val := by
    intro hd
    apply hx
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_eq_zero_iff x.val p).2 hd
  have hc : x.val.Coprime p := ((prime.coprime_iff_not_dvd).2 hdiv).symm
  exact ⟨ZMod.unitOfCoprime x.val (hc.mul_right hc), by simp [ZMod.coe_unitOfCoprime]⟩

private theorem normalize_ordered {p : ℕ} [Fact p.Prime] {A B : Finset (G p)}
    {i j : ZMod p} (hij : i ≠ j)
    (hi : (fiber A i).Nonempty) (hj : (fiber A j).Nonempty)
    (hcard : (fiber A j).card ≤ (fiber A i).card)
    (support : ∀ x ∈ A, q p x = i ∨ q p x = j)
    (hm : Mix A B) (hr : Rot A B) :
    ∃ C D : Finset (G p), C.card = A.card ∧ D.card = B.card ∧
      Mix C D ∧ Rot C D ∧ (∀ x ∈ C, q p x = 0 ∨ q p x = 1) ∧
      (fiber C 1).Nonempty ∧ (fiber C 1).card ≤ (fiber C 0).card := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have qai := (mem_fiber.mp ha).2
  have qbj := (mem_fiber.mp hb).2
  obtain ⟨u, hu⟩ := unit_of_q_ne_zero (x := b-a) (by
    rw [map_sub, qbj, qai]
    exact sub_ne_zero.mpr hij.symm)
  let shift : G p := -(↑u⁻¹ : G p)*a
  let C := BasisSpan014.affine u⁻¹ shift A
  let D := BasisSpan014.affine u⁻¹ 0 B
  let f (x : G p) := (↑u⁻¹ : G p)*x+shift
  have hq (x : G p) : q p (f x) = q p (↑u⁻¹ : G p)*(q p x-i) := by
    have he : f x = (↑u⁻¹ : G p)*(x-a) := by dsimp [f, shift]; ring
    rw [he, map_mul, map_sub, qai]
  have hq1 : q p (↑u⁻¹ : G p)*(j-i) = 1 := by
    have he : q p (u : G p) = j-i := by rw [hu, map_sub, qbj, qai]
    rw [← he, ← map_mul, Units.inv_mul, map_one]
  have hqj (x : G p) : q p (f x) = 1 ↔ q p x = j := by
    rw [hq, ← hq1, mul_right_inj' (Units.isUnit _ |>.map (q p)).ne_zero, sub_left_inj]
  have hqi (x : G p) : q p (f x) = 0 ↔ q p x = i := by
    rw [hq, mul_eq_zero, or_iff_right (Units.isUnit _ |>.map (q p)).ne_zero, sub_eq_zero]
  have row1 : fiber C 1 = (fiber A j).image f := by
    simp only [C, BasisSpan014.affine, fiber, Finset.filter_image]
    apply congrArg (Finset.image f)
    ext x
    simp only [Finset.mem_filter]
    change x ∈ A ∧ q p (f x) = 1 ↔ x ∈ A ∧ q p x = j
    rw [hqj]
  have row0 : fiber C 0 = (fiber A i).image f := by
    simp only [C, BasisSpan014.affine, fiber, Finset.filter_image]
    apply congrArg (Finset.image f)
    ext x
    simp only [Finset.mem_filter]
    change x ∈ A ∧ q p (f x) = 0 ↔ x ∈ A ∧ q p x = i
    rw [hqi]
  have inj : Function.Injective f := by
    intro x y h
    have hh := add_right_cancel h
    have he := congrArg ((↑u : G p)*·) hh
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using he
  obtain ⟨hMC,hRC⟩ := BasisSpan014.affine_coverage (n := p*p)
    (show BasisSpan014.Mixed A B from hm) (show BasisSpan014.Same A B from hr) u⁻¹ shift 0
  refine ⟨C,D,BasisSpan014.card_affine ..,BasisSpan014.card_affine ..,hMC,hRC,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (support y hy).imp (hqi y).2 (hqj y).2
  · rw [row1]
    exact ⟨f b,Finset.mem_image_of_mem f hb⟩
  · rwa [row1,row0,Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]

/-- The actual exponents of one side meet exactly two distinct quotient classes. -/
def PhysicalTwoCosets {p : ℕ} (S : Finset (DihedralGroup (p*p))) (reflections : Bool) : Prop :=
  let member (x : G p) := (if reflections then sr x else r x) ∈ S
  ∃ i j : ZMod p, i ≠ j ∧
    (∃ a, member a ∧ q p a = i) ∧ (∃ b, member b ∧ q p b = j) ∧
    ∀ x, member x → q p x = i ∨ q p x = j

/-- A size-$(2p+1)$ physical basis with a two-coset side yields normalized exponent sets. -/
theorem normalize_physical {p : ℕ} [Fact p.Prime] {S : Finset (DihedralGroup (p*p))}
    {side : Bool} (hS : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) (size : S.card = 2*p+1)
    (hside : PhysicalTwoCosets S side) :
    ∃ C D : Finset (G p), C.card+D.card=2*p+1 ∧
      Mix C D ∧ Rot C D ∧ (∀ x ∈ C, q p x = 0 ∨ q p x = 1) ∧
      (fiber C 1).Nonempty ∧ (fiber C 1).card ≤ (fiber C 0).card := by
  have prime : p.Prime := Fact.out
  let _ : NeZero (p*p) := ⟨Nat.mul_ne_zero prime.ne_zero prime.ne_zero⟩
  obtain ⟨hs,_,hm,hr⟩ := BasisSpan014.split_basis hS
  have bridge {A B : Finset (G p)} {i j : ZMod p} (hij : i ≠ j)
      (hi : (fiber A i).Nonempty) (hj : (fiber A j).Nonempty)
      (supp : ∀ x ∈ A, q p x = i ∨ q p x = j)
      (hm' : Mix A B) (hr' : Rot A B) (sameSize : A.card + B.card = 2*p+1) :
      ∃ C D : Finset (G p), C.card+D.card=2*p+1 ∧
        Mix C D ∧ Rot C D ∧ (∀ x ∈ C, q p x = 0 ∨ q p x = 1) ∧
        (fiber C 1).Nonempty ∧ (fiber C 1).card ≤ (fiber C 0).card := by
    by_cases ordered : (fiber A j).card ≤ (fiber A i).card
    · obtain ⟨C,D,hC,hD,hM,hR,hSupport,hPos,hCards⟩ :=
        normalize_ordered hij hi hj ordered supp hm' hr'
      exact ⟨C,D,by simpa only [hC,hD] using sameSize,hM,hR,hSupport,hPos,hCards⟩
    · obtain ⟨C,D,hC,hD,hM,hR,hSupport,hPos,hCards⟩ :=
        normalize_ordered hij.symm hj hi (Nat.le_of_lt (Nat.lt_of_not_ge ordered))
          (fun x hx => (supp x hx).symm) hm' hr'
      exact ⟨C,D,by simpa only [hC,hD] using sameSize,hM,hR,hSupport,hPos,hCards⟩
  obtain ⟨i,j,hij,⟨a,ha,qa⟩,⟨b,hb,qb⟩,hSupport⟩ := hside
  cases side with
  | true =>
    obtain ⟨hm',hr'⟩ := BasisSpan014.swap hm hr
    exact bridge hij
      ⟨a,mem_fiber.mpr ⟨(BasisSpan014.mem_reflections S a).2 ha,qa⟩⟩
      ⟨b,mem_fiber.mpr ⟨(BasisSpan014.mem_reflections S b).2 hb,qb⟩⟩
      (fun x hx => hSupport x ((BasisSpan014.mem_reflections S x).1 hx))
      hm' hr' (by rw [add_comm,hs,size])
  | false =>
    change r a ∈ S at ha
    change r b ∈ S at hb
    apply bridge (A := BasisSpan014.rotations S) (B := BasisSpan014.reflections S)
      (i := -i) (j := -j) (neg_injective.ne hij) _ _ _ hm hr (hs.trans size)
    · exact ⟨-a,mem_fiber.mpr
        ⟨(BasisSpan014.mem_rotations S (-a)).2 (by simpa only [neg_neg] using ha),
          by rw [map_neg,qa]⟩⟩
    · exact ⟨-b,mem_fiber.mpr
        ⟨(BasisSpan014.mem_rotations S (-b)).2 (by simpa only [neg_neg] using hb),
          by rw [map_neg,qb]⟩⟩
    · intro x hx
      have h := hSupport (-x) ((BasisSpan014.mem_rotations S x).1 hx)
      simpa only [map_neg, neg_eq_iff_eq_neg] using h

end Two020
