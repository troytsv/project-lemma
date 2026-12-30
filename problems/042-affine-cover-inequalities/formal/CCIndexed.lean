import CCPieces

namespace CriticalJoin
open Finset
set_option autoImplicit false

variable {α : Type*} {H : Finset (Finset α)} {V : Finset α}

variable {ι : Type*} [DecidableEq α] {I : Finset ι} {F : ι → Finset α}

/-- IDs whose absence patterns meet a component. Distinct IDs may have equal patterns. -/
def participants (I : Finset ι) (F : ι → Finset α) (C : Finset α) : Finset ι :=
  I.filter fun x => (F x ∩ C).Nonempty

theorem loads {a : α} (ha : a ∈ V) :
    (participants I F V).filter (fun i => a ∈ F i) = I.filter (fun i => a ∈ F i) := by
  ext i
  simp only [participants,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,⟨a,mem_inter.mpr ⟨h.2,ha⟩⟩⟩,h.2⟩⟩

theorem id_bound {J : Finset ι} (sub : J ⊆ I) (meet : ∀ a ∈ V, ∃ i ∈ J, a ∈ F i) :
    (I.image F).coveringNum V ≤ J.card := by
  have cv : (I.image F).IsFamilyCover V (J.image F) := by
    refine ⟨image_mono F sub,?_⟩
    intro a ha
    obtain ⟨i,hi,hit⟩ := meet a ha
    exact ⟨F i,mem_image_of_mem _ hi,hit⟩
  exact (coveringNum_le_card cv).trans card_image_le

/-- One ID per member of a minimum cover suffices. Discard representatives
missing the target. Minimality then gives the precise cardinality. -/
theorem choose_ids (covered : ∀ a ∈ V, ∃ i ∈ I, a ∈ F i) :
    ∃ J ⊆ participants I F V, J.card = (I.image F).coveringNum V ∧
      ∀ a ∈ V, ∃ i ∈ J, a ∈ F i := by
  classical
  have raw : (I.image F).IsCoveredBy V := by
    intro a ha
    obtain ⟨i,hi,hit⟩ := covered a ha
    exact ⟨F i,mem_image_of_mem _ hi,hit⟩
  obtain ⟨K,good,ct⟩ := exists_isFamilyCover_card_eq_coveringNum raw
  have pick (q : K) : ∃ i ∈ I, F i = q.1 := mem_image.mp (good.1 q.2)
  let f (q : K) := (pick q).choose
  have spec (q : K) : f q ∈ I ∧ F (f q) = q.1 := (pick q).choose_spec
  let J := (K.attach.image f) ∩ participants I F V
  have hit : ∀ a ∈ V, ∃ i ∈ J, a ∈ F i := by
    intro a ha
    obtain ⟨Q,hQ,aq⟩ := good.2 a ha
    let q : K := ⟨Q,hQ⟩
    have atQ : a ∈ F (f q) := by rw [(spec q).2]; exact aq
    exact ⟨f q,mem_inter.mpr ⟨mem_image_of_mem _ (mem_attach _ _),
      mem_filter.mpr ⟨(spec q).1,⟨a,mem_inter.mpr ⟨atQ,ha⟩⟩⟩⟩,atQ⟩
  have ji : J ⊆ I := Subset.trans inter_subset_right (filter_subset _ _)
  refine ⟨J,inter_subset_right,le_antisymm ?_ (id_bound ji hit),hit⟩
  calc
    J.card ≤ (K.attach.image f).card := card_le_card inter_subset_left
    _ ≤ K.attach.card := card_image_le
    _ = _ := card_attach.trans ct

end CriticalJoin
