import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import BasisSpan014

open scoped BigOperators

namespace OneOverlap020

open AddMonoidAlgebra

variable {G : Type*} [AddCommGroup G]

noncomputable def reverse : AddMonoidAlgebra ℤ G ≃+* AddMonoidAlgebra ℤ G :=
  mapDomainRingEquiv ℤ (AddEquiv.neg G)

@[simp] theorem coeff_reverse (f : AddMonoidAlgebra ℤ G) (x : G) :
    (reverse f).coeff x = f.coeff (-x) := by
  rw [reverse, coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  rfl

variable [Fintype G]

def augmentation (f : AddMonoidAlgebra ℤ G) : ℤ :=
  ∑ x, f.coeff x

private theorem coeff_product (f g : AddMonoidAlgebra ℤ G) (x : G) :
    (f * g).coeff x = ∑ y, f.coeff y * g.coeff (-y + x) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]

/-- An integral autocorrelation of unit mass supported at zero has a unique point. -/
theorem single_of_reversed_mul_eq_one (u : AddMonoidAlgebra ℤ G)
    (hunit : u * reverse u = 1) (hmass : augmentation u = 1) :
    ∃ x : G, u = single x 1 := by
  classical
  have hsum : ∑ x, u.coeff x * u.coeff x = 1 := by
    have h := congrArg (fun z : AddMonoidAlgebra ℤ G ↦ z.coeff 0) hunit
    simpa only [coeff_product, add_zero, coeff_reverse, neg_neg, coeff_one_zero] using h
  obtain ⟨x, hx⟩ : ∃ x, u.coeff x ≠ 0 := by
    by_contra! h
    simp [augmentation, h] at hmass
  let sq : G → ℤ := fun y ↦ u.coeff y * u.coeff y
  have hpos : 0 < sq x := mul_self_pos.mpr hx
  have hsplit := Finset.sum_erase_add Finset.univ sq (Finset.mem_univ x)
  have hsum' : ∑ i, sq i = 1 := hsum
  rw [hsum'] at hsplit
  have hzero : ∑ y ∈ Finset.univ.erase x, sq y = 0 := by
    have hnonneg : 0 ≤ ∑ y ∈ Finset.univ.erase x, sq y :=
      Finset.sum_nonneg fun y _ ↦ mul_self_nonneg (u.coeff y)
    omega
  have hothers (y : G) (hy : y ≠ x) : u.coeff y = 0 := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ ↦ mul_self_nonneg (u.coeff y))).mp hzero y (by simpa)
    exact (mul_eq_zero.mp hs).elim id id
  have hmass' : u.coeff x = 1 := by
    rw [augmentation, Finset.sum_eq_single x] at hmass
    · exact hmass
    · exact fun y _ hy ↦ hothers y hy
    · simp
  refine ⟨x, AddMonoidAlgebra.ext (Finsupp.ext fun y ↦ ?_)⟩
  by_cases hy : y = x
  · subst y
    simpa using hmass'
  · simpa [hy, Ne.symm hy] using hothers y hy

/-- The sum of all basis elements of the finite group. -/
noncomputable def total : AddMonoidAlgebra ℤ G :=
  ∑ x : G, single x 1

omit [AddCommGroup G] in
@[simp] theorem coeff_total (x : G) : (total : AddMonoidAlgebra ℤ G).coeff x = 1 := by
  classical
  simp [total, coeff_sum, Finsupp.single_apply]

omit [Fintype G] in
@[simp] theorem reverse_reverse (f : AddMonoidAlgebra ℤ G) : reverse (reverse f) = f := by
  apply AddMonoidAlgebra.ext
  ext x
  simp

@[simp] theorem reverse_total : reverse (total : AddMonoidAlgebra ℤ G) = total := by
  apply AddMonoidAlgebra.ext
  ext x
  simp

omit [Fintype G] in
@[simp] theorem reverse_single (x : G) (r : ℤ) :
    reverse (single x r) = single (-x) r := by
  exact mapDomainRingEquiv_single (AddEquiv.neg G) r x

omit [AddCommGroup G] in
@[simp] theorem augmentation_total : augmentation (total : AddMonoidAlgebra ℤ G) =
    (Fintype.card G : ℤ) := by
  simp [augmentation]

@[simp] theorem augmentation_one : augmentation (1 : AddMonoidAlgebra ℤ G) = 1 := by
  classical
  simp [augmentation, one_def, Finsupp.single_apply]

omit [AddCommGroup G] in
@[simp] theorem augmentation_single (x : G) : augmentation (single x 1) = 1 := by
  classical
  simp [augmentation, Finsupp.single_apply]

@[simp] theorem augmentation_add (f g : AddMonoidAlgebra ℤ G) :
    augmentation (f + g) = augmentation f + augmentation g := by
  simp [augmentation, coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]

@[simp] theorem augmentation_sub (f g : AddMonoidAlgebra ℤ G) :
    augmentation (f - g) = augmentation f - augmentation g := by
  simp [augmentation, coeff_sub, Finsupp.sub_apply, Finset.sum_sub_distrib]

@[simp] theorem augmentation_reverse (f : AddMonoidAlgebra ℤ G) :
    augmentation (reverse f) = augmentation f := by
  simpa [augmentation] using (AddEquiv.neg G).toEquiv.sum_comp (fun x => f.coeff x)

@[simp] theorem augmentation_mul (f g : AddMonoidAlgebra ℤ G) :
    augmentation (f * g) = augmentation f * augmentation g := by
  classical
  unfold augmentation
  simp only [coeff_product]
  calc
    (∑ x, ∑ y, f.coeff y * g.coeff (-y + x)) =
        ∑ y, ∑ x, f.coeff y * g.coeff (-y + x) := Finset.sum_comm
    _ = ∑ y, f.coeff y * ∑ x, g.coeff x := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.addLeft (-y)) (fun x ↦ g.coeff x)
    _ = _ := (Finset.sum_mul ..).symm

theorem mul_total (f : AddMonoidAlgebra ℤ G) :
    f * total = (augmentation f : AddMonoidAlgebra ℤ G) * total := by
  apply AddMonoidAlgebra.ext
  ext x
  classical
  rw [intCast_def, coeff_single_mul_apply]
  simp [coeff_product, augmentation]

private theorem cancel_mate {a b x y : AddMonoidAlgebra ℤ G} (hab : a * b = total + 1)
    (hxy : x * b = y * b) (hmass : augmentation x = augmentation y) : x = y := by
  have expand (z : AddMonoidAlgebra ℤ G) : (z * b) * a =
      ((augmentation z : AddMonoidAlgebra ℤ G) * total) + z := by
    rw [mul_assoc, mul_comm b a, hab, mul_add, mul_one, mul_total z]
  have he := congrArg (· * a) hxy
  rw [expand x, expand y, hmass] at he
  exact add_left_cancel he

/-- With the repeated cross-sum at zero, reversing both factors amounts to opposite shifts. -/
theorem reverse_eq_opposite_shifts (a b : AddMonoidAlgebra ℤ G) (hab : a * b = total + 1) :
    ∃ c : G, reverse a = single c 1 * a ∧ reverse b = single (-c) 1 * b := by
  let n : ℤ := Fintype.card G
  have hmass : augmentation a * augmentation b = n + 1 := by
    simpa [n] using congrArg augmentation hab
  have habr : reverse a * reverse b = total + 1 := by
    simpa using congrArg reverse hab
  let u := reverse a * b - total
  have humass : augmentation u = 1 := by
    simp [u, hmass, n]
  have huunit : u * reverse u = 1 := by
    have htotal : (total : AddMonoidAlgebra ℤ G) * total =
        (n : AddMonoidAlgebra ℤ G) * total := by simpa [n] using mul_total (total : AddMonoidAlgebra ℤ G)
    calc
      u * reverse u = (a * b) * (reverse a * reverse b) -
          (reverse a * b) * total - (a * reverse b) * total + total * total := by
        simp only [u, map_sub, map_mul, reverse_reverse, reverse_total]
        ring
      _ = 1 := by
        rw [hab, habr, mul_total (reverse a * b), mul_total (a * reverse b)]
        simp only [augmentation_mul, augmentation_reverse, hmass, Int.cast_add, Int.cast_one]
        rw [show (total + 1 : AddMonoidAlgebra ℤ G) * (total + 1) =
             total * total + total + total + 1 by ring, htotal]
        ring
  obtain ⟨c, hc⟩ := single_of_reversed_mul_eq_one u huunit humass
  have hcross : reverse a * b = total + single c 1 := by
    exact sub_eq_iff_eq_add.mp hc |>.trans (add_comm _ _)
  have hcross' : reverse b * a = total + single (-c) 1 := by
    simpa [mul_comm] using congrArg reverse hcross
  refine ⟨c, cancel_mate hab ?_ (by simp), cancel_mate (by rwa [mul_comm b a]) ?_ (by simp)⟩
  · rw [hcross, mul_assoc, hab, mul_add, mul_one, mul_total, augmentation_single, Int.cast_one, one_mul]
  · rw [hcross', mul_assoc, mul_comm b a, hab, mul_add, mul_one, mul_total, augmentation_single,
      Int.cast_one, one_mul]

/-- A normalized one-overlap convolution on a group in which every element can be halved
can be translated to two symmetric factors without moving its doubled sum. -/
theorem center_normalized (halve : ∀ x : G, ∃ t : G, t + t = x)
    (a b : AddMonoidAlgebra ℤ G) (hab : a * b = total + 1) :
    ∃ t : G, reverse (single t 1 * a) = single t 1 * a ∧
      reverse (single (-t) 1 * b) = single (-t) 1 * b ∧
      (single t 1 * a) * (single (-t) 1 * b) = total + 1 := by
  rcases reverse_eq_opposite_shifts a b hab with ⟨c, ha, hb⟩
  obtain ⟨t, ht⟩ := halve c
  have shift_cancel : single t (1 : ℤ) * single (-t) 1 = 1 := by
    rw [single_mul_single, add_neg_cancel, one_mul, one_def]
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [map_mul, reverse_single, ha, ← mul_assoc, single_mul_single, one_mul, ← ht]
    simp
  · rw [map_mul, reverse_single, hb, ← mul_assoc, single_mul_single, one_mul, neg_neg, ← ht]
    simp
  · rw [mul_mul_mul_comm, shift_cancel, one_mul, hab]

/-- Indicator of a finite set, interpreted in the integral additive group ring. -/
noncomputable def indicator (s : Finset G) : AddMonoidAlgebra ℤ G :=
  ∑ x ∈ s, single x 1

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem coeff_indicator [DecidableEq G] (s : Finset G) (x : G) :
    (indicator s).coeff x = if x ∈ s then 1 else 0 := by
  simp [indicator, coeff_sum, Finsupp.single_apply]

omit [AddCommGroup G] in
@[simp] theorem augmentation_indicator (s : Finset G) :
    augmentation (indicator s) = (s.card : ℤ) := by
  classical
  simp [augmentation, coeff_indicator]

omit [Fintype G] in
/-- Each coefficient of the indicator product counts ordered representations of a sum. -/
theorem coeff_indicator_mul [DecidableEq G] (a b : Finset G) (x : G) :
    (indicator a * indicator b).coeff x =
      (((a ×ˢ b).filter fun y ↦ y.1 + y.2 = x).card : ℤ) := by
  rw [indicator, indicator, Finset.sum_mul]
  simp_rw [Finset.mul_sum, single_mul_single, one_mul]
  have hp := Finset.sum_product (s := a) (t := b) (f := fun y : G × G ↦ single (y.1+y.2) (1 : ℤ))
  rw [← hp, coeff_sum]
  simp [Finsupp.single_apply]

/-- When the domain has exactly one surplus pair, every sum but one is represented once. -/
theorem indicator_product_of_cover_one_extra (a b : Finset G)
    (hcover : ∀ x : G, ∃ y ∈ a, ∃ z ∈ b, y + z = x)
    (hcard : a.card * b.card = Fintype.card G + 1) :
    ∃ x : G, indicator a * indicator b = total + single x 1 := by
  classical
  let u := indicator a * indicator b - total
  have hn (x : G) : 0 ≤ u.coeff x := by
    obtain ⟨y, hy, z, hz, h⟩ := hcover x
    simp [u, coeff_sub, Finsupp.sub_apply, coeff_indicator_mul]
    exact ⟨(y,z), by simp [hy, hz, h]⟩
  have htot : ∑ x, u.coeff x = 1 := by
    have hint : (a.card : ℤ) * (b.card : ℤ) = (Fintype.card G : ℤ) + 1 := by
      exact_mod_cast hcard
    change augmentation u = 1
    simp [u, hint]
  obtain ⟨x, hx⟩ : ∃ x, 0 < u.coeff x := by
    by_contra! h
    have hp : (∑ x : G, u.coeff x) ≤ 0 := Finset.sum_nonpos (fun x _ ↦ h x)
    rw [htot] at hp
    omega
  have hsplit := Finset.sum_erase_add Finset.univ (fun y ↦ u.coeff y) (Finset.mem_univ x)
  rw [htot] at hsplit
  have hzero : ∑ y ∈ Finset.univ.erase x, u.coeff y = 0 := by
    have hnonneg : 0 ≤ ∑ y ∈ Finset.univ.erase x, u.coeff y :=
      Finset.sum_nonneg fun y _ ↦ hn y
    omega
  have hux : u = single x 1 := by
    apply AddMonoidAlgebra.ext
    ext y
    by_cases hy : y = x
    · subst y
      simp
      omega
    · have hothers := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hn y)).mp hzero y
        (by simpa)
      simpa [Ne.symm hy] using hothers
  exact ⟨x, (sub_eq_iff_eq_add.mp hux).trans (add_comm _ _)⟩

/-- Translation as a finite set, with the same additive convention as the group ring. -/
def translate (x : G) (s : Finset G) : Finset G :=
  s.map (Equiv.addLeft x).toEmbedding

omit [Fintype G] in
@[simp] theorem mem_translate (x y : G) (s : Finset G) :
    y ∈ translate x s ↔ -x + y ∈ s := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h
    simpa [add_assoc] using hz
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨-x+y, h, by simp⟩

omit [Fintype G] in
@[simp] theorem indicator_translate (x : G) (s : Finset G) :
    indicator (translate x s) = single x 1 * indicator s := by
  classical
  apply AddMonoidAlgebra.ext
  ext y
  simp

omit [Fintype G] in
private theorem negate_mem_of_reverse_eq {s : Finset G}
    (hs : reverse (indicator s) = indicator s) (x : G) : x ∈ s ↔ -x ∈ s := by
  classical
  have h := congrArg (fun f : AddMonoidAlgebra ℤ G ↦ f.coeff x) hs
  simp only [coeff_reverse, coeff_indicator] at h
  by_cases hx : x ∈ s <;> by_cases hn : -x ∈ s <;> simp_all

/-- A one-overlap cross-cover admits symmetric finite-set translates, with its unique
double cross-sum at zero. -/
theorem center_one_overlap_finsets (halve : ∀ x : G, ∃ t : G, t+t=x)
    (a b : Finset G) (hcover : ∀ x : G, ∃ y ∈ a, ∃ z ∈ b, y + z = x)
    (hcard : a.card * b.card = Fintype.card G + 1) :
    ∃ v w : G,
      (∀ x, x ∈ translate v a ↔ -x ∈ translate v a) ∧
      (∀ x, x ∈ translate w b ↔ -x ∈ translate w b) ∧
      indicator (translate v a) * indicator (translate w b) = total + 1 := by
  obtain ⟨d, hd⟩ := indicator_product_of_cover_one_extra a b hcover hcard
  have hnorm : indicator a * indicator (translate (-d) b) = total + 1 := by
    rw [indicator_translate, mul_left_comm, hd, mul_add, mul_total (single (-d) 1),
        augmentation_single, Int.cast_one, one_mul, single_mul_single, neg_add_cancel,
        one_mul, one_def]
  obtain ⟨t, ha, hb, hcross⟩ := center_normalized halve _ _ hnorm
  have htranslate : single (-t) 1 * indicator (translate (-d) b) =
      indicator (translate (-t-d) b) := by
    rw [indicator_translate, indicator_translate, ← mul_assoc, single_mul_single, one_mul,
      sub_eq_add_neg]
  rw [← indicator_translate] at ha hcross
  rw [htranslate] at hb hcross
  exact ⟨t, -t-d, negate_mem_of_reverse_eq ha, negate_mem_of_reverse_eq hb, hcross⟩

/-- Finite-set centering in every odd cyclic group, stated with actual cross-cover
and cardinality hypotheses. -/
theorem center_one_overlap_zmod {n : ℕ} [NeZero n] (hn : Odd n)
    (a b : Finset (ZMod n))
    (hcover : ∀ x : ZMod n, ∃ y ∈ a, ∃ z ∈ b, y + z = x)
    (hcard : a.card * b.card = n + 1) :
    ∃ v w : ZMod n,
      (∀ x, x ∈ translate v a ↔ -x ∈ translate v a) ∧
      (∀ x, x ∈ translate w b ↔ -x ∈ translate w b) ∧
      indicator (translate v a) * indicator (translate w b) = total + 1 := by
  let hc := Nat.coprime_two_left.mpr hn
  have halve (x : ZMod n) : ∃ t : ZMod n, t + t = x := by
    let u := ZMod.unitOfCoprime 2 hc
    refine ⟨(↑u⁻¹ : ZMod n) * x, ?_⟩
    have hu : (u : ZMod n) = 2 := by
      exact (ZMod.coe_unitOfCoprime 2 hc).trans (Nat.cast_two)
    rw [← two_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  apply center_one_overlap_finsets halve a b hcover
  simpa using hcard

/-- Exact ordered cross-representation counts in both directions. -/
theorem indicator_product_iff_representation_counts [DecidableEq G] (a b : Finset G) (d : G) :
    indicator a * indicator b = total + single d 1 ↔
      ∀ x : G, ((a ×ˢ b).filter fun y ↦ y.1 + y.2 = x).card =
        if x = d then 2 else 1 := by
  constructor
  · intro he x
    have h := congrArg (fun f : AddMonoidAlgebra ℤ G ↦ f.coeff x) he
    simp only [coeff_indicator_mul, coeff_add, Finsupp.add_apply, coeff_total, coeff_single] at h
    by_cases hx : x = d
    · subst x
      simp at h ⊢
      exact_mod_cast h
    · simp [hx] at h ⊢
      exact_mod_cast h
  · intro h
    apply AddMonoidAlgebra.ext
    ext x
    rw [coeff_indicator_mul, h, coeff_add, Finsupp.add_apply, coeff_total, coeff_single]
    by_cases hx : x = d
    · subst x
      simp
    · simp [hx]

private theorem translate_eq_affine {n : ℕ} (x : ZMod n) (s : Finset (ZMod n)) :
    translate x s = BasisSpan014.affine 1 x s := by
  classical
  ext y
  rw [mem_translate, BasisSpan014.affine, Finset.mem_image]
  simp only [Units.val_one, one_mul]
  constructor
  · intro h
    exact ⟨-x+y, h, by abel⟩
  · rintro ⟨z,hz,rfl⟩
    simpa [add_comm z x, add_assoc] using hz

/-- For a dihedral difference basis with odd rotation order at the one-surplus split, its
physical exponent sets have centered translates with every rotation still represented. -/
theorem center_physical_one_overlap {n : ℕ} [NeZero n] (hn : Odd n)
    {S : Finset (DihedralGroup n)} (hS : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g)
    (hcard : (BasisSpan014.rotations S).card * (BasisSpan014.reflections S).card = n + 1) :
    let a := BasisSpan014.rotations S
    let b := BasisSpan014.reflections S
    ∃ v w : ZMod n,
      (∀ x, x ∈ translate v a ↔ -x ∈ translate v a) ∧
      (∀ x, x ∈ translate w b ↔ -x ∈ translate w b) ∧
      BasisSpan014.Same (translate v a) (translate w b) ∧
      indicator (translate v a) * indicator (translate w b) = total + 1 := by
  obtain ⟨_, _, hm, hs⟩ := BasisSpan014.split_basis hS
  obtain ⟨v, w, ha, hb, hcross⟩ := center_one_overlap_zmod hn _ _ hm hcard
  refine ⟨v, w, ha, hb, ?_, hcross⟩
  rw [translate_eq_affine, translate_eq_affine]
  exact (BasisSpan014.affine_coverage hm hs 1 v w).2

#print axioms center_physical_one_overlap
#print axioms indicator_product_iff_representation_counts
#print axioms coeff_indicator_mul
#print axioms indicator_product_of_cover_one_extra
#print axioms center_one_overlap_zmod
#print axioms single_of_reversed_mul_eq_one
#print axioms reverse_eq_opposite_shifts
#print axioms center_normalized

end OneOverlap020
