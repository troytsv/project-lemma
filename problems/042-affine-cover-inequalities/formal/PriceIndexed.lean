import PriceTriangle

/-! Version on a single indexed support. Only the three membership bits of each
nonempty surviving trace are needed. All prices use its original size. -/
namespace RealPrice

theorem indexed {ι : Type*} {S : Finset ι} {s : ι → ℕ} {x : ι → ℝ}
    (p q r : ι → Bool)
    (h : ∀ i ∈ S, Valid (s i) (x i) ∧ (p i ∨ q i ∨ r i) ∧ ¬(p i ∧ q i ∧ r i) ∧
      ((p i ∧ q i ∨ p i ∧ r i ∨ q i ∧ r i) → 2 ≤ s i))
    (hp : (∑ i ∈ S, if p i then x i else 0) = 1)
    (hq : (∑ i ∈ S, if q i then x i else 0) = 1)
    (hr : (∑ i ∈ S, if r i then x i else 0) = 1) :
    111/4 ≤ ∑ i ∈ S, C (s i) (x i) := by
  let a := S.filter fun i => p i ∧ ¬ q i ∧ ¬ r i
  let b := S.filter fun i => ¬ p i ∧ q i ∧ ¬ r i
  let c := S.filter fun i => ¬ p i ∧ ¬ q i ∧ r i
  let ab := S.filter fun i => p i ∧ q i ∧ ¬ r i
  let ac := S.filter fun i => p i ∧ ¬ q i ∧ r i
  let bc := S.filter fun i => ¬ p i ∧ q i ∧ r i
  have smallGroup : ∀ U ⊆ S, Good U s x 1 := by
    intro U hu i hi
    have vi := (h i (hu hi)).1
    exact ⟨vi, vi.1⟩
  have ga : Good a s x 1 := smallGroup _ (Finset.filter_subset _ _)
  have gb : Good b s x 1 := smallGroup _ (Finset.filter_subset _ _)
  have gc : Good c s x 1 := smallGroup _ (Finset.filter_subset _ _)
  have gu : Good ab s x 2 := by
    intro i hi
    obtain ⟨hi,pi,qi,_⟩ := Finset.mem_filter.mp hi
    exact ⟨(h i hi).1, (h i hi).2.2.2 (Or.inl ⟨pi,qi⟩)⟩
  have gv : Good ac s x 2 := by
    intro i hi
    obtain ⟨hi,pi,_,ri⟩ := Finset.mem_filter.mp hi
    exact ⟨(h i hi).1, (h i hi).2.2.2 (Or.inr (Or.inl ⟨pi,ri⟩))⟩
  have gw : Good bc s x 2 := by
    intro i hi
    obtain ⟨hi,_,qi,ri⟩ := Finset.mem_filter.mp hi
    exact ⟨(h i hi).1, (h i hi).2.2.2 (Or.inr (Or.inr ⟨qi,ri⟩))⟩
  have ha : mass a x + mass ab x + mass ac x = 1 := by
    rw [← hp]
    simp only [a, ab, ac, mass, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have v := (h i hi).2.2.1
    cases pi : p i <;> cases qi : q i <;> cases ri : r i <;> simp [pi,qi,ri] at v ⊢
  have hb : mass b x + mass ab x + mass bc x = 1 := by
    rw [← hq]
    simp only [b, ab, bc, mass, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have v := (h i hi).2.2.1
    cases pi : p i <;> cases qi : q i <;> cases ri : r i <;> simp [pi,qi,ri] at v ⊢
  have hc : mass c x + mass ac x + mass bc x = 1 := by
    rw [← hr]
    simp only [c, ac, bc, mass, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have v := (h i hi).2.2.1
    cases pi : p i <;> cases qi : q i <;> cases ri : r i <;> simp [pi,qi,ri] at v ⊢
  refine (triangle ga gb gc gu gv gw ha hb hc).trans_eq ?_
  simp only [a,b,c,ab,ac,bc,cost,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have v := (h i hi).2.1
  have w := (h i hi).2.2.1
  cases pi : p i <;> cases qi : q i <;> cases ri : r i <;> simp [pi,qi,ri] at v w ⊢

end RealPrice
