module

public import Lemma040.S16Pivot
public import Lemma040.S16Contact

@[expose] public section

namespace Sparse16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {α ι : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- No nonzero vector supported on the live columns preserves all row sums. -/
def Rigid (X : Finset α) (I : Finset ι) (a : ι → α → K) (u : α → K) : Prop :=
  ∀ d : α → K, (∀ x ∈ X, u x = 0 → d x = 0) →
    (∀ i ∈ I, (∑ x ∈ X, a i x * d x) = 0) → ∀ x ∈ X, d x = 0

/-- Every nonzero balanced direction has a negative coordinate. -/
private theorem falls (X : Finset α) (I : Finset ι) (a : ι → α → K)
    (ha : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ a i x)
    (hit : ∀ x ∈ X, ∃ i ∈ I, 0 < a i x)
    (d : α → K) (live : ∃ x ∈ X, d x ≠ 0)
    (ker : ∀ i ∈ I, (∑ x ∈ X, a i x * d x) = 0) :
    ∃ x ∈ X, d x < 0 := by
  by_contra h
  have hd : ∀ x ∈ X, 0 ≤ d x := fun x hx =>
    le_of_not_gt fun bad => h ⟨x,hx,bad⟩
  obtain ⟨x,hx,dx⟩ := live
  obtain ⟨i,hi,px⟩ := hit x hx
  have hpos := mul_pos px (lt_of_le_of_ne (hd x hx) (Ne.symm dx))
  have he : a i x * d x ≤ ∑ y ∈ X, a i y * d y :=
    single_le_sum (f := fun y => a i y * d y)
      (fun y hy => mul_nonneg (ha i hi y hy) (hd y hy)) hx
  rw [ker i hi] at he
  exact hpos.not_ge he

private theorem direction (X : Finset α) (I : Finset ι) (a : ι → α → K) (c u : α → K)
    (ha : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ a i x)
    (hit : ∀ x ∈ X, ∃ i ∈ I, 0 < a i x)
    (free : ¬ Rigid X I a u) :
    ∃ d : α → K, (∀ x ∈ X, u x = 0 → d x = 0) ∧
      (∀ i ∈ I, (∑ x ∈ X, a i x * d x) = 0) ∧
      0 ≤ (∑ x ∈ X, c x * d x) ∧ (∃ x ∈ X, d x < 0) := by
  unfold Rigid at free
  obtain ⟨d,hn⟩ := not_forall.mp free
  obtain ⟨hd,hn⟩ := Classical.not_imp.mp hn
  obtain ⟨ker,hn⟩ := Classical.not_imp.mp hn
  obtain ⟨x,hn⟩ := not_forall.mp hn
  obtain ⟨hx,live⟩ := Classical.not_imp.mp hn
  rcases le_total 0 (∑ y ∈ X, c y * d y) with h | h
  · exact ⟨d,hd,ker,h,falls X I a ha hit d ⟨x,hx,live⟩ ker⟩
  · have rev (i : ι) (hi : i ∈ I) : (∑ y ∈ X, a i y * (-d y)) = 0 := by
      simp only [mul_neg,sum_neg_distrib,ker i hi,neg_zero]
    refine ⟨fun y => -d y,fun y hy hz => (congrArg Neg.neg (hd y hy hz)).trans neg_zero,rev,?_,
      falls X I a ha hit (fun y => -d y) ⟨x,hx,neg_ne_zero.mpr live⟩ rev⟩
    simpa only [mul_neg,sum_neg_distrib] using (neg_nonneg.mpr h)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem along (X : Finset α) (c u d : α → K) (t : K) :
    (∑ x ∈ X, c x * (u x + t * d x)) =
      (∑ x ∈ X, c x * u x) + t * ∑ x ∈ X, c x * d x := by
  simp only [mul_add,sum_add_distrib]
  rw [mul_sum]
  exact congrArg ((∑ x ∈ X, c x * u x) + ·)
    (sum_congr rfl fun x _ => mul_left_comm (c x) t (d x))

/-- Compress in a direction chosen by the objective, preserving all equalities.
Repeated contacts are allowed, so no tie-breaking is needed. -/
theorem compress [DecidableEq α] (X : Finset α) (I : Finset ι)
    (a : ι → α → K) (c u : α → K)
    (ha : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ a i x)
    (hit : ∀ x ∈ X, ∃ i ∈ I, 0 < a i x)
    (hu : ∀ x ∈ X, 0 ≤ u x) :
    ∃ v : α → K, (∀ x ∈ X, 0 ≤ v x) ∧ (∀ x ∈ X, u x = 0 → v x = 0) ∧
      (∀ i ∈ I, (∑ x ∈ X, a i x * v x) = ∑ x ∈ X, a i x * u x) ∧
      (∑ x ∈ X, c x * u x) ≤ (∑ x ∈ X, c x * v x) ∧ Rigid X I a v := by
  generalize hn : (X.filter fun x => 0 < u x).card = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases rigid : Rigid X I a u
    · exact ⟨u,hu,fun _ _ h => h,fun _ _ => rfl,le_rfl,rigid⟩
    obtain ⟨d,hz,ker,gain,negative⟩ := direction X I a c u ha hit rigid
    obtain ⟨t,ht,hv,x,hx,pos,hzero⟩ := contact X u d hu hz negative
    let v (y : α) := u y + t * d y
    have stay (y : α) (hy : y ∈ X) (h : u y = 0) : v y = 0 := by
      unfold v
      rw [h,hz y hy h,mul_zero,zero_add]
    have smaller : (X.filter fun y => 0 < v y).card < n := by
      rw [← hn]
      apply card_lt_card
      constructor
      · intro y hy
        obtain ⟨mem,positive⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem,lt_of_le_of_ne (hu y mem)
          (fun e => (ne_of_gt positive) (stay y mem e.symm))⟩
      · intro sub
        exact (ne_of_gt (mem_filter.mp (sub (mem_filter.mpr ⟨hx,pos⟩))).2) hzero
    obtain ⟨w,hw,zeros,rows,mass,regular⟩ := ih _ smaller v hv rfl
    refine ⟨w,hw,fun y hy h => zeros y hy (stay y hy h),?_,?_,regular⟩
    · intro i hi
      rw [rows i hi,show (∑ x ∈ X, a i x * v x) = _ from along X (a i) u d t,
        ker i hi,mul_zero,add_zero]
    · apply le_trans _ mass
      rw [show (∑ x ∈ X, c x * v x) = _ from along X c u d t]
      exact le_add_of_nonneg_right (mul_nonneg ht.le gain)

omit [IsStrictOrderedRing K] in
theorem rigid_size [DecidableEq α] [DecidableEq ι] (X : Finset α) (I : Finset ι)
    (a : ι → α → K) (u : α → K) (h : Rigid X I a u) :
    (X.filter fun x => 0 < u x).card ≤ I.card := by
  apply le_of_not_gt
  intro many
  obtain ⟨p,⟨x,hx,px⟩,hp⟩ := dependence (X.filter fun x => 0 < u x) I a many
  let d (y : α) := if 0 < u y then p y else 0
  have hd : ∀ y ∈ X, u y = 0 → d y = 0 := by
    intro y _ e
    simp [d,e]
  have ker (i : ι) (hi : i ∈ I) : (∑ y ∈ X, a i y * d y) = 0 := by
    simp only [d,mul_ite,mul_zero,← sum_filter]
    exact hp i hi
  obtain ⟨hm,ux⟩ := mem_filter.mp hx
  have bad := h d hd ker x hm
  rw [show d x = p x from ite_eq_left ux] at bad
  exact px bad

end Sparse16
