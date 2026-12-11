import OneOverlapCenter020
import PhysicalDefinitions020

/-! Physical and arithmetic specifications for one-surplus dihedral splits. -/

namespace OneOverlap020.PhysicalSpecification

open DihedralGroup Finset

variable {n : ℕ}

/-- The actual exponent of either mixed quotient is reflection minus rotation. -/
theorem differenceBasis_iff_quotient_coverage (S : Finset (DihedralGroup n)) :
    DifferenceBasis S ↔ RotationCovered (rotationExponents S) (reflectionExponents S) ∧
      ReflectionCovered (rotationExponents S) (reflectionExponents S) := by
  constructor
  · intro cover
    constructor
    · intro d
      obtain ⟨x, hx, y, hy, hxy⟩ := cover (r d)
      cases x <;> cases y
      · exact Or.inl ⟨_, (mem_rotationExponents _ _).2 hx, _, (mem_rotationExponents _ _).2 hy,
          r.inj (by simpa only [inv_r, r_mul_r, sub_eq_add_neg] using hxy)⟩
      · simp at hxy
      · simp at hxy
      · exact Or.inr ⟨_, (mem_reflectionExponents _ _).2 hx, _, (mem_reflectionExponents _ _).2 hy,
          r.inj (by simpa only [inv_sr, sr_mul_sr] using hxy)⟩
    · intro d
      obtain ⟨x, hx, y, hy, hxy⟩ := cover (sr d)
      cases x <;> cases y
      · simp at hxy
      · exact ⟨_, (mem_rotationExponents _ _).2 hx, _, (mem_reflectionExponents _ _).2 hy,
          sr.inj (by simpa only [inv_sr, r_mul_sr] using hxy)⟩
      · exact ⟨_, (mem_rotationExponents _ _).2 hy, _, (mem_reflectionExponents _ _).2 hx,
          sr.inj (by simpa only [inv_r, sr_mul_r, sub_eq_add_neg] using hxy)⟩
      · simp at hxy
  · intro ⟨rot, refl⟩ g
    cases g with
    | r d =>
      rcases rot d with ⟨a, ha, a', ha', hd⟩ | ⟨b, hb, b', hb', hd⟩
      · exact ⟨r a, by simpa using ha, r a', by simpa using ha',
          by simpa only [inv_r, r_mul_r, sub_eq_add_neg] using congrArg r hd⟩
      · exact ⟨sr b, by simpa using hb, sr b', by simpa using hb', by simp only [inv_sr, sr_mul_sr, hd]⟩
    | sr d =>
      obtain ⟨a, ha, b, hb, hd⟩ := refl d
      exact ⟨r a, by simpa using ha, sr b, by simpa using hb, by simp only [inv_sr, r_mul_sr, hd]⟩

/-- The legacy addition convention uses the image of the raw rotation set under negation. -/
theorem legacy_rotations_eq_negate (S : Finset (DihedralGroup n)) :
    BasisSpan014.rotations S = (rotationExponents S).map (Equiv.neg (ZMod n)).toEmbedding := by
  classical
  ext i
  rw [BasisSpan014.mem_rotations, mem_map]
  constructor
  · intro hi
    exact ⟨-i, (mem_rotationExponents _ _).2 hi, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using (mem_rotationExponents _ _).1 hj

theorem legacy_reflections_eq (S : Finset (DihedralGroup n)) :
    BasisSpan014.reflections S = reflectionExponents S := by
  ext i
  simp

theorem legacy_rotations_card (S : Finset (DihedralGroup n)) :
    (BasisSpan014.rotations S).card = (rotationExponents S).card := by
  rw [legacy_rotations_eq_negate, card_map]

theorem exponent_cards_sum (S : Finset (DihedralGroup n)) :
    (rotationExponents S).card + (reflectionExponents S).card = S.card := by
  classical
  let A := (rotationExponents S).map (rotationEmbedding n)
  let B := (reflectionExponents S).map (reflectionEmbedding n)
  have ha (g : DihedralGroup n) : g ∈ A ↔ ∃ i, r i = g ∧ g ∈ S := by
    constructor
    · rintro h
      obtain ⟨i, hi, rfl⟩ := mem_map.mp h
      exact ⟨i, rfl, (mem_rotationExponents _ _).1 hi⟩
    · rintro ⟨i, rfl, hi⟩
      exact mem_map.mpr ⟨i, (mem_rotationExponents _ _).2 hi, rfl⟩
  have hb (g : DihedralGroup n) : g ∈ B ↔ ∃ i, sr i = g ∧ g ∈ S := by
    constructor
    · rintro h
      obtain ⟨i, hi, rfl⟩ := mem_map.mp h
      exact ⟨i, rfl, (mem_reflectionExponents _ _).1 hi⟩
    · rintro ⟨i, rfl, hi⟩
      exact mem_map.mpr ⟨i, (mem_reflectionExponents _ _).2 hi, rfl⟩
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨i, rfl, _⟩ := (ha _).1 hg
    obtain ⟨j, hj, _⟩ := (hb _).1 hg'
    cases hj
  have hfull : A ∪ B = S := by
    ext g
    rw [mem_union, ha, hb]
    constructor
    · rintro (⟨_, _, hg⟩ | ⟨_, _, hg⟩) <;> exact hg
    · intro hg
      cases g with
      | r i => exact Or.inl ⟨i, rfl, hg⟩
      | sr i => exact Or.inr ⟨i, rfl, hg⟩
  simpa only [A, B, card_map] using (card_union_of_disjoint hdisj).symm.trans (congrArg card hfull)

private theorem sorted_split {p a b : ℕ} (hsort : a ≤ b) (hsize : a + b = 2*p+1)
    (hproduct : a*b = p*p+1) :
    ∃ s, p = s*(s+1)+1 ∧ a = p-s ∧ b = p+s+1 := by
  let s := p-a
  have ha : a + s = p := by dsimp [s]; omega
  have hb : b = p+s+1 := by omega
  have hmul : a*b + s*b = p*b := by rw [← add_mul, ha]
  have hcancel : p = s*(s+1)+1 := by rw [hproduct, hb] at hmul; nlinarith
  exact ⟨s, hcancel, by omega, hb⟩

/-- All rotation and reflection sizes at total size `2*p+1` and one surplus cross pair. -/
theorem sharp_one_surplus_split_iff (p a b : ℕ) :
    a + b = 2*p+1 ∧ a*b = p*p+1 ↔
      ∃ s, p = s*(s+1)+1 ∧ ((a = p-s ∧ b = p+s+1) ∨ (a = p+s+1 ∧ b = p-s)) := by
  constructor
  · rintro ⟨hsize, hproduct⟩
    rcases le_total a b with h | h
    · obtain ⟨s, hs, ha, hb⟩ := sorted_split h hsize hproduct
      exact ⟨s, hs, Or.inl ⟨ha, hb⟩⟩
    · obtain ⟨s, hs, hb, ha⟩ := sorted_split h (by simpa [add_comm] using hsize)
        (by simpa [mul_comm] using hproduct)
      exact ⟨s, hs, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨s, hp, h | h⟩
    all_goals
      have hle : s ≤ p := by nlinarith
      have hs : p - s + s = p := Nat.sub_add_cancel hle
      have hmul : (p-s)*(p+s+1) + s*(p+s+1) = p*(p+s+1) := by rw [← add_mul, hs]
      have hprod : (p-s)*(p+s+1) = p*p+1 := by nlinarith
      rcases h with ⟨ha, hb⟩
      rw [ha, hb]
      constructor <;> first | omega | simpa [mul_comm] using hprod

/-- The one-surplus split stated directly in terms of the cardinality of a physical set. -/
theorem physical_sharp_one_surplus_iff (p : ℕ) (S : Finset (DihedralGroup (p*p))) :
    S.card = 2*p+1 ∧ (rotationExponents S).card * (reflectionExponents S).card = p*p+1 ↔
    ∃ s, p = s*(s+1)+1 ∧ HasSplit S (p-s) (p+s+1) := by
  rw [← exponent_cards_sum S, sharp_one_surplus_split_iff]
  rfl

theorem excludes_sharp_one_surplus_of_excludes_split {p s : ℕ} (hp : p = s*(s+1)+1)
    (S : Finset (DihedralGroup (p*p))) (exclude : ¬ HasSplit S (p-s) (p+s+1)) :
    ¬ (S.card = 2*p+1 ∧ (rotationExponents S).card * (reflectionExponents S).card = p*p+1) := by
  have strict : StrictMono (fun t : ℕ => t*(t+1)+1) := by
    intro a b hab
    have hlt := Nat.mul_lt_mul_of_pos_right hab (show 0 < a+1 by omega)
    have hle := Nat.mul_le_mul_left b (show a+1 ≤ b+1 by omega)
    exact Nat.add_lt_add_right (hlt.trans_le hle) 1
  intro counts
  obtain ⟨t, ht, hsplit⟩ := (physical_sharp_one_surplus_iff p S).1 counts
  have he : t = s := strict.injective (ht.symm.trans hp)
  exact exclude (he ▸ hsplit)

theorem legacy_hasSplit (S : Finset (DihedralGroup n)) (a b : ℕ) :
    HasSplit S a b ↔
      (((BasisSpan014.rotations S).card = a ∧ (BasisSpan014.reflections S).card = b) ∨
       ((BasisSpan014.rotations S).card = b ∧ (BasisSpan014.reflections S).card = a)) := by
  rw [legacy_rotations_card, legacy_reflections_eq]
  rfl

private theorem reflectionRepresentationCount_eq_sum_count {A B : Finset (ZMod n)}
    (hA : ∀ x, x ∈ A ↔ -x ∈ A) (d : ZMod n) :
    reflectionRepresentationCount A B d = ((A ×ˢ B).filter fun ab => ab.1 + ab.2 = d).card := by
  let e : ZMod n × ZMod n ≃ ZMod n × ZMod n := (Equiv.neg _).prodCongr (Equiv.refl _)
  apply card_bijective e e.bijective
  intro ab
  simp only [mem_filter, mem_product]
  change (_ ∧ ab.2 - ab.1 = d) ↔ ((-ab.1 ∈ A ∧ ab.2 ∈ B) ∧ -ab.1 + ab.2 = d)
  rw [← hA ab.1, sub_eq_add_neg, add_comm ab.2]

/-- The standard one-overlap centering theorem applied to a physical difference basis.
Both translations are expressed on the original exponents and the mixed count uses `b-a`. -/
theorem centered_physical_exponents [NeZero n] (odd : Odd n) (S : Finset (DihedralGroup n))
    (basis : DifferenceBasis S)
    (product : (rotationExponents S).card * (reflectionExponents S).card = n+1) :
    ∃ v w : ZMod n,
      let A := translate v (rotationExponents S)
      let B := translate w (reflectionExponents S)
      (∀ x, x ∈ A ↔ -x ∈ A) ∧ (∀ x, x ∈ B ↔ -x ∈ B) ∧ RotationCovered A B ∧
      ∀ d, reflectionRepresentationCount A B d = if d = 0 then 2 else 1 := by
  have legacyProduct : (BasisSpan014.rotations S).card * (BasisSpan014.reflections S).card = n+1 := by
    rwa [legacy_rotations_card, legacy_reflections_eq]
  obtain ⟨v, w, hA, hB, hrot, hcross⟩ := center_physical_one_overlap odd basis legacyProduct
  let A := translate v (BasisSpan014.rotations S)
  let B := translate w (BasisSpan014.reflections S)
  have hrawA : A = translate (-v) (rotationExponents S) := by
    ext i
    have hneg : -(-v + -i) = v + i := by abel
    calc
      i ∈ A ↔ -i ∈ A := hA i
      _ ↔ r (v + i) ∈ S := by simp only [A, mem_translate, BasisSpan014.mem_rotations, hneg]
      _ ↔ i ∈ translate (-v) (rotationExponents S) := by
        simp only [mem_translate, mem_rotationExponents, neg_neg]
  have hrawB : B = translate w (reflectionExponents S) := by
    change translate w (BasisSpan014.reflections S) = _
    rw [legacy_reflections_eq]
  refine ⟨-v, w, ?_⟩
  dsimp only
  rw [← hrawA, ← hrawB]
  refine ⟨hA, hB, ?_, ?_⟩
  · intro d
    rcases hrot d with h | ⟨b, hb, b', hb', he⟩
    · exact Or.inl h
    · exact Or.inr ⟨b', hb', b, hb, he⟩
  · intro d
    rw [reflectionRepresentationCount_eq_sum_count hA]
    apply (indicator_product_iff_representation_counts A B 0).1 _ d
    simpa only [AddMonoidAlgebra.one_def] using hcross

#print axioms differenceBasis_iff_quotient_coverage
#print axioms physical_sharp_one_surplus_iff
#print axioms centered_physical_exponents

end OneOverlap020.PhysicalSpecification
