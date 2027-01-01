import CCCommon

namespace CriticalJoin.Restrict.Common
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U C A : Finset α}

theorem other_side (s : Side I F W C) (ne : C ≠ W) : Side I F W (W \ C) := by
  refine ⟨sdiff_subset, ?_, disjoint_left.mpr ?_⟩
  · by_contra empty
    apply ne
    refine Finset.Subset.antisymm s.1 ?_
    intro x hx
    by_contra miss
    exact empty ⟨x, mem_sdiff.mpr ⟨hx,miss⟩⟩
  · intro i hi hj
    obtain ⟨hI,x,hx,hf⟩ := mem_active.mp hj
    obtain ⟨hw,no⟩ := mem_sdiff.mp hx
    have hc : x ∈ C := by
      by_contra miss
      exact no (mem_sdiff.mpr ⟨hw,miss⟩)
    exact disjoint_left.mp s.2.2 (mem_active.mpr ⟨hI,x,hc,hf⟩) hi

theorem proper_split (h : ¬ Unsplit I F W) : ∃ C, Side I F W C ∧ C ≠ W := by
  by_contra no
  apply h
  intro C s
  by_contra ne
  exact no ⟨C,s,ne⟩

/-- Two labels of a critical side cannot share an ID if they exhaust that side.
Consequently one label alone is already a side of the ambient restriction. -/
private theorem split_pair (cv : Covered I F W) (s : Side I F W C)
    (cc : Critical I F C) (size : C.card = 2) :
    ∃ x ∈ C, Side I F W {x} := by
  classical
  obtain ⟨x,hx⟩ := s.2.1
  refine ⟨x,hx,Subset.trans (singleton_subset_iff.mpr hx) s.1,
    ⟨x,mem_singleton_self _⟩,disjoint_left.mpr ?_⟩
  intro i hi hj
  obtain ⟨hI,z,hz,hf⟩ := mem_active.mp hi
  have fx : x ∈ F i := (mem_singleton.mp hz) ▸ hf
  obtain ⟨_,y,hy,fy⟩ := mem_active.mp hj
  obtain ⟨hw,miss⟩ := mem_sdiff.mp hy
  have cy : y ∈ C := by
    by_contra no
    exact disjoint_left.mp s.2.2 (mem_active.mpr ⟨hI,x,hx,fx⟩)
      (mem_active.mpr ⟨hI,y,mem_sdiff.mpr ⟨hw,no⟩,fy⟩)
  have ey : y ∈ C.erase x := mem_erase.mpr ⟨fun e => miss (mem_singleton.mpr e),cy⟩
  have eq : {y} = C.erase x := by
    refine Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr ey) ?_
    simp [card_erase_of_mem hx,size]
  have upper : rank I F C ≤ ({i} : Finset ι).card := by
    refine id_bound (I := I) (F := F) (V := C) (J := {i}) (singleton_subset_iff.mpr hI) ?_
    intro a ha
    refine ⟨i,mem_singleton_self _,?_⟩
    by_cases ax : a = x
    · exact ax.symm ▸ fx
    have ay : a ∈ ({y} : Finset α) := eq.symm ▸ mem_erase.mpr ⟨ax,ha⟩
    exact (mem_singleton.mp ay).symm ▸ fy
  rw [card_singleton] at upper
  have lower : 0 < rank I F (C.erase x) := by
    obtain ⟨J,_,ct,hit⟩ := choose_ids (I := I) (F := F) (V := C.erase x)
      (cv.mono (Subset.trans (erase_subset _ _) s.1))
    obtain ⟨j,hj,_⟩ := hit y ey
    have pos : 0 < J.card := card_pos.mpr ⟨j,hj⟩
    rw [ct] at pos
    exact pos
  have drop := cc x hx
  omega

/-- Minimize within A over all actual triples, retaining the cutting triple
of the chosen side. Subsequent comparisons may change the cutting triple. -/
theorem pick_small (cv : Covered I F W)
    (off : ∀ U, Triple I F W U → Critical I F (W \ U) ∧ ¬ Unsplit I F (W \ U))
    (t : Triple I F W U) (a : Side I F (W \ U) A) (ne : A ≠ W \ U) :
    ∃ V C, Triple I F W V ∧ Side I F (W \ V) C ∧ C ≠ W \ V ∧ C ⊆ A ∧
      C.card ≠ 2 ∧ ∀ Y H, Triple I F W Y → Side I F (W \ Y) H →
        H ≠ W \ Y → H ⊆ C → C ⊆ H := by
  classical
  let P (n : ℕ) := ∃ V C, Triple I F W V ∧ Side I F (W \ V) C ∧
    C ≠ W \ V ∧ C ⊆ A ∧ C.card = n
  have init : ∃ n, P n := ⟨A.card,U,A,t,a,ne,Subset.refl A,rfl⟩
  obtain ⟨V,C,v,s,proper,ca,ct⟩ := Nat.find_spec init
  have least : ∀ Y H, Triple I F W Y → Side I F (W \ Y) H →
      H ≠ W \ Y → H ⊆ C → C ⊆ H := by
    intro Y H ty sh diff hc
    have bound : P H.card := ⟨Y,H,ty,sh,diff,Subset.trans hc ca,rfl⟩
    have eq := Finset.eq_of_subset_of_card_le hc (ct.le.trans (Nat.find_min' init bound))
    exact fun _ hx => eq.symm ▸ hx
  refine ⟨V,C,v,s,proper,ca,?_,least⟩
  intro size
  have cut : Covered I F (W \ V) := cv.mono sdiff_subset
  have cc := critical_side cut (off V v).1 s
  obtain ⟨x,hx,sx⟩ := split_pair cut s cc size
  have sub : ({x} : Finset α) ⊆ C := singleton_subset_iff.mpr hx
  have diff : ({x} : Finset α) ≠ W \ V := by
    intro eq
    apply proper
    refine Finset.Subset.antisymm s.1 ?_
    rw [← eq]
    exact sub
  have le := card_le_card (least V {x} v sx diff sub)
  rw [size,card_singleton] at le
  omega

end CriticalJoin.Restrict.Common
