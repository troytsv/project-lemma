import ESStep
import GCDefs

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict ExactSparse
set_option autoImplicit false
universe u v

variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {x : ι → ℝ}

/-- Keep all requested loads without increasing mass. Only IDs with a positive
input weight and a nonempty trace on W can survive. -/
theorem reduce_loads (F : ι → Finset α) (W : Finset α) (nn : ∀ i ∈ I, 0 ≤ x i) :
    ∃ (J : Finset ι) (y : ι → ℝ), J ⊆ I ∧ (∀ i ∈ J, 0 < x i) ∧
      (∀ i ∈ J, 0 < y i) ∧ (∀ i ∈ J, 0 < orig F W i) ∧
      (∀ i, i ∉ J → y i = 0) ∧ J.card ≤ W.card ∧ mass J y ≤ mass I x ∧
      ∀ a ∈ W, (∑ i ∈ J, if a ∈ F i then y i else 0) =
        ∑ i ∈ I, if a ∈ F i then x i else 0 := by
  classical
  let A := active I F W
  have sub : A ⊆ I := filter_subset _ _
  let M (a : α) (i : ι) : ℝ := if a ∈ F i then 1 else 0
  have mat : ∀ a ∈ W, ∀ i ∈ A, 0 ≤ M a i := by
    intro a _ i _
    unfold M
    split
    · exact zero_le_one
    · exact le_rfl
  have hit : ∀ i ∈ A, ∃ a ∈ W, 0 < M a i := by
    intro i hi
    obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
    obtain ⟨hf,hw⟩ := mem_inter.mp ha
    exact ⟨a,hw,by simp [M,hf]⟩
  obtain ⟨v,nv,keep,rows,gain,rigid⟩ :=
    compress A W M (fun _ => -1) x mat hit (fun i h => nn i (sub h))
  let J := A.filter fun i => 0 < v i
  have ja : J ⊆ A := filter_subset _ _
  let y (i : ι) := if i ∈ J then v i else 0
  have onJ (i : ι) (hi : i ∈ J) : y i = v i := ite_eq_left hi
  have gone (i : ι) (hi : i ∈ A) (hj : i ∉ J) : v i = 0 :=
    le_antisymm (le_of_not_gt (fun h => hj (mem_filter.mpr ⟨hi,h⟩))) (nv i hi)
  have same (f : ι → ℝ → ℝ) (hz : ∀ i, f i 0 = 0) :
      (∑ i ∈ J, f i (y i)) = ∑ i ∈ A, f i (v i) := by
    calc
      _ = ∑ i ∈ J, f i (v i) := sum_congr rfl fun i hi => congrArg (f i) (onJ i hi)
      _ = _ := sum_subset ja fun i hi hj => (congrArg (f i) (gone i hi hj)).trans (hz i)
  refine ⟨J,y,Subset.trans ja sub,?_,?_,?_,fun _ hn => ite_eq_right hn,rigid_size A W M v rigid,?_,?_⟩
  · intro i hi
    exact lt_of_le_of_ne (nn i (sub (ja hi))) (fun h =>
      (ne_of_gt (mem_filter.mp hi).2) (keep i (ja hi) h.symm))
  · intro i hi
    rw [onJ i hi]
    exact (mem_filter.mp hi).2
  · intro i hi
    exact card_pos.mpr (mem_filter.mp (ja hi)).2
  · have bound : (∑ i ∈ A, v i) ≤ ∑ i ∈ A, x i := by
      simpa only [neg_one_mul, sum_neg_distrib, neg_le_neg_iff] using gain
    exact (same (fun _ t => t) (fun _ => rfl)).le.trans
      (bound.trans (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn i hi)))
  · intro a ha
    calc
      _ = ∑ i ∈ A, if a ∈ F i then v i else 0 :=
        same (fun i t => if a ∈ F i then t else 0) (by intro i; simp)
      _ = ∑ i ∈ A, if a ∈ F i then x i else 0 := by
        simpa only [M, ite_mul, one_mul, zero_mul] using rows a ha
      _ = _ := by
        apply sum_subset sub
        intro i hi out
        exact ite_eq_right fun h => out (mem_filter.mpr ⟨hi,a,mem_inter.mpr ⟨h,ha⟩⟩)

end CriticalJoin.Greedy
