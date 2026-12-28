module

public import Lemma040.HSRows
public import Lemma040.HSBudget

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {A : Family} {w v : Weight} {S : Mask}

theorem mem_four (hs : S ∈ fours A v) : S ∈ A ∧ 0 < v S ∧ S.card = 4 := by
  obtain ⟨hl,h4⟩ := mem_filter.mp hs
  obtain ⟨ha,pos⟩ := mem_filter.mp hl
  exact ⟨ha,pos,h4⟩

theorem mem_large (hs : S ∈ larger A v) : S ∈ A ∧ 0 < v S ∧ 5 ≤ S.card := by
  obtain ⟨hl,h5⟩ := mem_filter.mp hs
  obtain ⟨ha,pos⟩ := mem_filter.mp hl
  exact ⟨ha,pos,h5⟩

theorem partition (h : Scaled A w v) :
    Disjoint (fours A v) (larger A v) ∧ fours A v ∪ larger A v = live A v := by
  constructor
  · apply disjoint_left.mpr
    intro T hm hn
    have a := (mem_four hm).2.2
    have b := (mem_large hn).2.2
    omega
  · ext S
    rw [mem_union, fours, larger, mem_filter, mem_filter]
    constructor
    · rintro (⟨ha,_⟩|⟨ha,_⟩) <;> exact ha
    · intro hl
      have sz := size h (mem_filter.mp hl).1
      by_cases eq : S.card = 4
      · exact Or.inl ⟨hl,eq⟩
      · exact Or.inr ⟨hl,by omega⟩

theorem split_mass (h : Scaled A w v) : U A v + H A v = 123 := by
  obtain ⟨dis,eq⟩ := partition h
  unfold U H
  rw [← sum_union dis,eq,← h.total]
  refine sum_subset (filter_subset _ _) ?_
  intro S ha hn
  exact le_antisymm (le_of_not_gt fun p => hn (mem_filter.mpr ⟨ha,p⟩)) (h.nonneg S ha)

theorem penalty (A : Family) (v : Weight) : 0 ≤ P A v := by
  apply sum_nonneg
  intro S hs
  have g := mem_large hs
  have a : (5:ℝ) ≤ S.card := by exact_mod_cast g.2.2
  exact mul_nonneg (sub_nonneg.mpr a) g.2.1.le

theorem incidence_cost (h : Scaled A w v) :
    4*U A v + 5*H A v + P A v ≤ 576 := by
  have small : 4*U A v = ∑ S ∈ fours A v, (S.card : ℝ)*v S := by
    unfold U
    rw [mul_sum]
    apply sum_congr rfl
    intro S hs
    rw [(mem_four hs).2.2,Nat.cast_ofNat]
  have large : 5*H A v + P A v = ∑ S ∈ larger A v, (S.card : ℝ)*v S := by
    unfold H P
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    rw [sub_mul, add_comm, sub_add_cancel]
  obtain ⟨dis,eq⟩ := partition h
  rw [add_assoc,small,large,← sum_union dis,eq]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (incidences h)
  intro S hs _
  exact mul_nonneg (Nat.cast_nonneg _) (h.nonneg S hs)

theorem split_count (h : Scaled A w v) :
    t A v + (larger A v).card ≤ 16 := by
  obtain ⟨dis,eq⟩ := partition h
  rw [t,← card_union_of_disjoint dis,eq]
  exact h.sparse

theorem residual_capacity (h : Scaled A w v) :
    4*H A v ≤ 57*(16-(t A v : ℝ)) + P A v := by
  have q : ((larger A v).card : ℝ) + (t A v : ℝ) ≤ 16 := by
    exact_mod_cast (show (larger A v).card + t A v ≤ 16 by
      rw [Nat.add_comm]; exact split_count h)
  calc
    _ ≤ ∑ S ∈ larger A v, (57 + ((S.card:ℝ)-5)*v S) := by
      unfold H
      rw [mul_sum]
      exact sum_le_sum fun S hs => cap5 h (mem_large hs).1 (mem_large hs).2.2
    _ = ((larger A v).card:ℝ)*57 + P A v := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,P]
    _ ≤ _ := by linarith only [q]

theorem bounds (h : Scaled A w v) : Bounds A v := by
  have z := split_mass h
  have p := penalty A v
  have r := residual_capacity h
  have nt := split_count h
  have top : t A v ≤ 16 := by omega
  have cap : U A v ≤ (t A v : ℝ)*7 := by
    unfold U t
    calc
      _ ≤ ∑ _S ∈ fours A v, (7:ℝ) :=
        sum_le_sum fun S hs => cap4 h (mem_four hs).1 (mem_four hs).2.2
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  obtain ⟨lo,hi,lim,bot⟩ := arithmetic _ _ _ _ z p (incidence_cost h) r cap top
  exact ⟨fun _ hs => size h hs,fun _ hs => cap4 h hs,z,p,lo,r,hi,lim,bot,top⟩

end Heavy16
