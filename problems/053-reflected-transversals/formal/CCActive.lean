import CCRestriction

namespace CriticalJoin.Restrict
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U C D : Finset α} {i : ι}

theorem mem_active :
    i ∈ active I F C ↔ i ∈ I ∧ ∃ x ∈ C, x ∈ F i := by
  constructor
  · intro h
    obtain ⟨hi,x,hx⟩ := mem_filter.mp h
    exact ⟨hi,x,(mem_inter.mp hx).2,(mem_inter.mp hx).1⟩
  · rintro ⟨hi,x,hc,hf⟩
    exact mem_filter.mpr ⟨hi,x,mem_inter.mpr ⟨hf,hc⟩⟩

omit [DecidableEq α] in
theorem Covered.mono (cv : Covered I F W) (h : U ⊆ W) : Covered I F U :=
  fun x hx => cv x (h hx)

theorem active_mono (h : U ⊆ W) : active I F U ⊆ active I F W := by
  intro j hj
  obtain ⟨hi,x,hx,hf⟩ := mem_active.mp hj
  exact mem_active.mpr ⟨hi,x,h hx,hf⟩

theorem mem_active_union :
    i ∈ active I F (C ∪ D) ↔ i ∈ active I F C ∨ i ∈ active I F D := by
  simp only [mem_active]
  constructor
  · rintro ⟨hi,x,hx,hf⟩
    rcases mem_union.mp hx with hc | hd
    · exact Or.inl ⟨hi,x,hc,hf⟩
    · exact Or.inr ⟨hi,x,hd,hf⟩
  · rintro (⟨hi,x,hx,hf⟩ | ⟨hi,x,hx,hf⟩)
    · exact ⟨hi,x,mem_union.mpr (Or.inl hx),hf⟩
    · exact ⟨hi,x,mem_union.mpr (Or.inr hx),hf⟩

open scoped Classical in
theorem active_union (I : Finset ι) (F : ι → Finset α) (C D : Finset α) :
    active I F (C ∪ D) = active I F C ∪ active I F D := by
  ext i
  exact mem_active_union.trans mem_union.symm

/-- The version for adding populations or weights, without comparing IDs. -/
theorem active_disjUnion (sep : Separated I F C D) :
    active I F (C ∪ D) = (active I F C).disjUnion (active I F D) sep := by
  ext i
  exact mem_active_union.trans mem_disjUnion.symm

theorem active_restrict (I : Finset ι) (F : ι → Finset α) (h : U ⊆ W) :
    active (active I F W) F U = active I F U := by
  ext i
  exact ⟨fun hi => mem_active.mpr ⟨(mem_active.mp (mem_active.mp hi).1).1,
      (mem_active.mp hi).2⟩,
    fun hi => mem_active.mpr ⟨active_mono h hi,(mem_active.mp hi).2⟩⟩

/-- Restrict the rows as well as the original index set. -/
theorem active_trace (I : Finset ι) (F : ι → Finset α) (h : U ⊆ W) :
    active (active I F W) (fun i => F i ∩ W) U = active I F U := by
  rw [← active_restrict I F h]
  ext i
  simp only [mem_active]
  constructor
  · rintro ⟨hi,x,hx,hf⟩
    exact ⟨hi,x,hx,(mem_inter.mp hf).1⟩
  · rintro ⟨hi,x,hx,hf⟩
    exact ⟨hi,x,hx,mem_inter.mpr ⟨hf,h hx⟩⟩

theorem covered_trace (cv : Covered I F U) (h : U ⊆ W) :
    Covered (active I F W) (fun i => F i ∩ W) U := by
  intro x hx
  obtain ⟨j,hj,hf⟩ := cv x hx
  exact ⟨j,mem_active.mpr ⟨hj,x,h hx,hf⟩,mem_inter.mpr ⟨hf,h hx⟩⟩

/-- A nonempty-use cover can be read on either side of a nested restriction. -/
theorem rank_trace (cv : Covered I F U) (h : U ⊆ W) :
    rank (active I F W) (fun i => F i ∩ W) U = rank I F U := by
  apply le_antisymm
  · obtain ⟨J,sub,ct,hit⟩ := choose_ids (I := I) (F := F) (V := U) cv
    apply le_trans _ ct.le
    refine id_bound (Subset.trans sub (active_mono h)) ?_
    intro x hx
    obtain ⟨j,hj,hf⟩ := hit x hx
    exact ⟨j,hj,mem_inter.mpr ⟨hf,h hx⟩⟩
  · obtain ⟨J,sub,ct,hit⟩ := choose_ids (I := active I F W)
      (F := fun i => F i ∩ W) (V := U) (covered_trace cv h)
    apply le_trans _ ct.le
    refine id_bound (J := J) ?_ ?_
    · intro j hj
      exact (mem_active.mp (mem_active.mp (sub hj)).1).1
    · intro x hx
      obtain ⟨j,hj,hf⟩ := hit x hx
      exact ⟨j,hj,(mem_inter.mp hf).1⟩

theorem Separated.mono {A B : Finset α} (sep : Separated I F C D)
    (a : A ⊆ C) (b : B ⊆ D) : Separated I F A B :=
  disjoint_left.mpr fun _ i j => disjoint_left.mp sep (active_mono a i) (active_mono b j)

end CriticalJoin.Restrict
