import GradedNumeric

namespace CoverForty.GradedPrice
open Finset Incidence BranchPrice

/-- Selected low masks must meet pairwise and fit each row's total budget. -/
def LowPack (s : State) (M : Finset ℕ) : Prop :=
  ∀ m ∈ M, (∀ n ∈ M.erase m, (m &&& n) ≠ 0) ∧
    (s.fixed.map fun t => maskExtra t m).sum + ∑ n ∈ M.erase m, maskExtra n m ≤ 5

instance (s : State) (M : Finset ℕ) : Decidable (LowPack s M) := by
  unfold LowPack
  infer_instance

theorem LowPack.mono {s : State} {M T : Finset ℕ} (valid : LowPack s T) (sub : M ⊆ T) :
    LowPack s M := by
  intro m hm
  obtain ⟨hit,room⟩ := valid m (sub hm)
  have incl := erase_subset_erase m sub
  exact ⟨fun n h => hit n (incl h),
    (Nat.add_le_add_left (sum_le_sum_of_subset (f := fun n => maskExtra n m) incl) _).trans room⟩

private theorem sum_toFinset_map_le (xs : List ℕ) (weight : ℕ → ℕ) :
    (∑ m ∈ xs.toFinset, weight m) ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons m ms ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : m ∈ ms.toFinset
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      omega

/-- Check that every legal extension spends strictly less than the target.
The weight sum ignoring legality is an upper bound at any node. -/
def packCheck (s : State) (weight : ℕ → ℕ) (limit : ℕ) (chosen : Finset ℕ) :
    List ℕ → Bool
  | [] => decide (0 < limit)
  | m :: ms =>
      if (List.map weight (m :: ms)).sum < limit then true
      else packCheck s weight limit chosen ms &&
        if m ∈ chosen ∨ ¬ LowPack s (insert m chosen) then true
        else packCheck s weight (limit - weight m) (insert m chosen) ms

theorem packCheck_sound {s : State} {weight : ℕ → ℕ} {limit : ℕ} {chosen T : Finset ℕ}
    {pool : List ℕ} (valid : packCheck s weight limit chosen pool = true)
    (contained : T ⊆ pool.toFinset) (dis : Disjoint T chosen)
    (legal : LowPack s (chosen ∪ T)) : (∑ m ∈ T, weight m) < limit := by
  induction pool generalizing limit chosen T with
  | nil =>
    have e : T = ∅ := by simpa using contained
    subst T
    simpa [packCheck] using (of_decide_eq_true valid : 0 < limit)
  | cons m ms ih =>
    by_cases bound : (List.map weight (m :: ms)).sum < limit
    · exact (sum_le_sum_of_subset (f := weight) contained).trans_lt
        ((sum_toFinset_map_le (m :: ms) weight).trans_lt bound)
    · have checks :
          (packCheck s weight limit chosen ms &&
            if m ∈ chosen ∨ ¬ LowPack s (insert m chosen) then true
            else packCheck s weight (limit - weight m) (insert m chosen) ms) = true := by
        simpa only [packCheck,ite_eq_right bound] using valid
      obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp checks
      have tail : T.erase m ⊆ ms.toFinset := by
        intro n hn
        obtain ⟨ne,inT⟩ := mem_erase.mp hn
        have found : n ∈ insert m ms.toFinset := by simpa only [List.toFinset_cons] using contained inT
        rcases mem_insert.mp found with e | mem
        · exact False.elim (ne e)
        · exact mem
      by_cases hm : m ∈ T
      · have mNot : m ∉ chosen := fun inP => disjoint_left.mp dis hm inP
        have sub : insert m chosen ⊆ chosen ∪ T :=
          insert_subset (mem_union_right _ hm) subset_union_left
        have good := legal.mono sub
        rw [ite_eq_right (not_or.mpr ⟨mNot,not_not.mpr good⟩)] at yes
        have dis' : Disjoint (T.erase m) (insert m chosen) := by
          apply disjoint_left.mpr
          intro x hx hP
          rcases mem_insert.mp hP with eq | hP
          · exact (mem_erase.mp hx).1 eq
          · exact disjoint_left.mp dis (mem_of_mem_erase hx) hP
        have all : insert m chosen ∪ T.erase m = chosen ∪ T := by
          ext x
          by_cases e : x = m <;> simp [e,hm,or_comm]
        have lt := ih yes tail dis' (all.symm ▸ legal)
        have tally := sum_erase_add (s := T) (f := weight) hm
        omega
      · have e : T.erase m = T := erase_eq_of_notMem hm
        rw [e] at tail
        exact ih no tail dis legal

#print axioms packCheck_sound
end CoverForty.GradedPrice
