module

public import Lemma038.StableFibreParts

@[expose] public section

/-! A canonical removal theorem for a square on independent order-three axes. -/

namespace AbelianFour.Stability
open AbelianTriple Finset FibreStep
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}

/-- Slice by one occupied coset at a time. No quotient section is needed. -/
theorem plane_retain (ap : Free S) (t : G) {a b : G} (pl : Plane a b) :
    ∃ R, Retains S (square t a b) R := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases ne : S.Nonempty
  · obtain ⟨c,hc⟩ := ne
    let P := S.filter (fun x => x-c ∈ Fibre.nine a b)
    let Q := S \ P
    have ps : P ⊆ S := filter_subset _ _
    have qs : Q ⊆ S := fun _ h => (mem_sdiff.mp h).1
    have inside : ∀ x ∈ P, InH a b (x-c) :=
      fun _ h => Fibre.mem_nine.mp (mem_filter.mp h).2
    have outside : ∀ x ∈ Q, ¬ InH a b (x-c) := by
      intro x hx h
      obtain ⟨m,k⟩ := mem_sdiff.mp hx
      exact k (mem_filter.mpr ⟨m,Fibre.mem_nine.mpr h⟩)
    have sub : Q ⊂ S := by
      apply (ssubset_iff_of_subset qs).mpr
      refine ⟨c,hc,fun h => outside c h ?_⟩
      rw [sub_self]
      exact Fibre.hzero a b
    have ds : Disjoint P Q := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    have eq : P ∪ Q = S := by rw [union_comm]; exact sdiff_union_of_subset ps
    have cp : ∃ U, Retains P (square t a b) U := by
      by_cases h : (sums P (square t a b)).card = 2*P.card
      · exact ⟨P,keep_all h⟩
      · exact ⟨∅,discard_small (ap.subset ps) t pl
          (plane_capacity (ap.subset ps) t c pl inside) h⟩
    obtain ⟨U,hu⟩ := cp
    obtain ⟨V,hv⟩ := ih Q sub (ap.subset qs)
    have keep := Retains.join (ap.subset ps) (ap.subset qs) (Fibre.square_free t pl)
      (by rw [Fibre.square_card t pl]; decide) ds (apart t c pl inside outside) hu hv
    rw [eq] at keep
    exact ⟨_,keep⟩
  · have h : S = ∅ := eq_empty_of_forall_notMem fun x hx => ne ⟨x,hx⟩
    exact ⟨S,keep_all (by simp [h,sums])⟩

theorem plane_delete (ap : Free S) (t : G) {a b : G} (pl : Plane a b) :
    ∃ R : Finset G, R ⊆ S ∧ S.card - R.card ≤
      4 * ((sums S (square t a b)).card - 2 * S.card) ∧
      (sums R (square t a b)).card = 2 * R.card := by
  obtain ⟨R,h⟩ := plane_retain ap t pl
  exact ⟨R,h.sub,h.cost,h.same⟩

/-- The remaining crosses are forced, and so is their full quotient condition. -/
theorem plane_greatest (ap : Free S) (t : G) {a b : G} (pl : Plane a b) :
    ∃ R : Finset G, R ⊆ S ∧ S.card - R.card ≤
      4 * ((sums S (square t a b)).card - 2 * S.card) ∧
      (sums R (square t a b)).card = 2 * R.card ∧
      (∀ U ⊆ S, (sums U (square t a b)).card = 2*U.card → U ⊆ R) ∧
      Free R ∧ Crosses R a b ∧ QuotFree R a b ∧ Free (occupiedCosets R a b) := by
  obtain ⟨R,h⟩ := plane_retain ap t pl
  have free := ap.subset h.sub
  have cr := plane_crosses free t pl h.same
  exact ⟨R,h.sub,h.cost,h.same,h.greatest,free,cr,(quotient_iff pl cr).mp free,
    (actual_quotient R pl cr).mp free⟩

theorem plane_positive (ap : Free S) (t : G) {a b : G} (pl : Plane a b)
    (small : 4*((sums S (square t a b)).card - 2*S.card) < S.card) :
    ∃ R : Finset G, R ⊆ S ∧ R.Nonempty ∧ S.card - R.card ≤
      4 * ((sums S (square t a b)).card - 2 * S.card) ∧
      (sums R (square t a b)).card = 2 * R.card ∧
      Crosses R a b ∧ QuotFree R a b ∧ Free (occupiedCosets R a b) ∧
      (∀ U ⊆ S, (sums U (square t a b)).card = 2*U.card → U ⊆ R ∧
        (R.card ≤ U.card → U = R)) := by
  obtain ⟨R,h,c,e,g,_,cr,q,q'⟩ := plane_greatest ap t pl
  exact ⟨R,h,card_pos.mp (by omega),c,e,cr,q,q',fun U sub u =>
    ⟨g U sub u,eq_of_subset_of_card_le (g U sub u)⟩⟩

end AbelianFour.Stability
