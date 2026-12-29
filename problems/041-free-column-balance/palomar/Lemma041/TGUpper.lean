module

public import Lemma041.TGLower

@[expose] public section

/-! Realize a deletion and coloring on the original binary columns. -/

namespace TestGraph
open Finset

variable {V E : Type*} [DecidableEq V] {P : E → Finset V} {D : Finset V} {c : V → Bool}

theorem build_legal (P : E → Finset V) (D : Finset V) (c : V → Bool)
    (i : V ⊕ ↥D) : Legal P (build P D c i) := by
  cases i <;> exact star_legal P _ _

theorem star_present (P : E → Finset V) (D : Finset V) (c : V → Bool) (x : V)
    (u : Bool) (h : x ∈ D ∨ c x = u) : ∃ i, build P D c i = star P x u := by
  by_cases hx : x ∈ D
  · cases u
    · exact ⟨.inl x, by simp [build, hx]⟩
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
  · exact ⟨.inl x, by simp [build, hx, h.resolve_left hx]⟩

variable [Fintype V]

theorem build_on (g : Good P) (h : Proper P D c) (e : E) (u : Bool) :
    ∃ i, build P D c i (some e) = true ∧ build P D c i none = u := by
  obtain ⟨x, y, hne, hx, hy, _⟩ := endpoints g e
  have ready : ∃ v ∈ P e, v ∈ D ∨ c v = u := by
    by_cases xd : x ∈ D
    · exact ⟨x, hx, Or.inl xd⟩
    by_cases yd : y ∈ D
    · exact ⟨y, hy, Or.inl yd⟩
    have hc := h e x y hx hy hne xd yd
    have either : c x = u ∨ c y = u :=
      (by decide : ∀ a b t : Bool, a ≠ b → a = t ∨ b = t) _ _ _ hc
    exact either.elim (fun a => ⟨x, hx, Or.inr a⟩) (fun a => ⟨y, hy, Or.inr a⟩)
  obtain ⟨v, hv, ha⟩ := ready
  obtain ⟨i, hi⟩ := star_present P D c v u ha
  exact ⟨i, by simp [hi, star, hv]⟩

theorem build_mixed (g : Good P) (h : Proper P D c) (e : E) (a u : Bool) :
    ∃ i, build P D c i (some e) = a ∧ build P D c i none = u := by
  cases a
  · obtain ⟨f, hfe, hd⟩ := apart g e
    obtain ⟨i, hi, hu⟩ := build_on g h f u
    refine ⟨i, ?_, hu⟩
    cases he : build P D c i (some e) with
    | false => rfl
    | true => exact (not_disjoint_iff.mpr
        (build_legal P D c i e f (Ne.symm hfe) he hi) hd).elim
  · exact build_on g h e u

theorem upper (g : Good P) (h : Proper P D c) : Valid P (build P D c) := by
  refine ⟨build_legal P D c, ?_⟩
  intro i j hij a b hext
  match i, j with
  | none, none => exact (hij rfl).elim
  | some e, none => exact build_mixed g h e a b
  | none, some f =>
    obtain ⟨r, hr, hs⟩ := build_mixed g h f b a
    exact ⟨r, hs, hr⟩
  | some e, some f =>
    obtain ⟨x, hx, hy⟩ := edge_pattern g (fun p => hij (congrArg some p)) (permitted hij hext)
    exact ⟨.inl x, hx, hy⟩

theorem distinct_centers (g : Good P) {x y : V} {u v : Bool}
    (h : star P x u = star P y v) : x = y := by
  obtain ⟨e, f, hne, he, hf⟩ := g.degree x
  have fwd (k : E) (hx : x ∈ P k) : y ∈ P k := by
    have ha := congrFun h (some k)
    simpa [star, hx] using ha
  exact single_meet g hne he hf (fwd e he) (fwd f hf)

theorem build_injective (g : Good P) (D : Finset V) (c : V → Bool) :
    Function.Injective (build P D c) := by
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (distinct_centers g h)
  · have hs : x = y.val := distinct_centers g h
    have hc := congrFun h none
    simp [build, star, hs, y.property] at hc
  · have hs : y = x.val := distinct_centers g h.symm
    have hc := congrFun h none
    simp [build, star, hs, x.property] at hc
  · exact congrArg Sum.inr (Subtype.ext (distinct_centers g h))

omit [DecidableEq V] in
theorem build_size (D : Finset V) :
    Fintype.card (V ⊕ ↥D) = Fintype.card V + D.card := by
  rw [Fintype.card_sum, Fintype.card_coe]

theorem build_count (P : E → Finset V) (D : Finset V) (c : V → Bool) (a : Bool) :
    countU (build P D c) a = classSize D c a + D.card := by
  let S := univ.filter fun v => v ∉ D ∧ c v = a
  have hs : Disjoint S D := by
    exact disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1
  change (univ.filter fun i => build P D c i none = a).card = S.card + D.card
  cases a
  · have eq : (univ.filter fun i => build P D c i none = false) =
        (S ∪ D).disjSum (∅ : Finset ↥D) := by
      ext i
      cases i with
      | inl x =>
        by_cases h : x ∈ D <;> simp [S, build, star, h]
      | inr y => simp [build, star]
    rw [eq, card_disjSum, card_union_of_disjoint hs, card_empty, Nat.add_zero]
  · have eq : (univ.filter fun i => build P D c i none = true) =
        S.disjSum (univ : Finset ↥D) := by
      ext i
      cases i with
      | inl x =>
        by_cases h : x ∈ D <;> simp [S, build, star, h]
      | inr y => simp [build, star]
    rw [eq, card_disjSum, card_univ, Fintype.card_coe]

theorem build_balanced (P : E → Finset V) (D : Finset V) (c : V → Bool) :
    Balanced (build P D c) ↔ EvenClasses D c := by
  unfold Balanced EvenClasses Within
  rw [build_count, build_count]
  omega

end TestGraph
