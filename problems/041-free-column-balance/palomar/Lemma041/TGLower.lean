module

public import Lemma041.TGPatterns

@[expose] public section

/-! Count the vertices missed by the rows of each color.
Every row, even an empty one, can be assigned an incident center. -/

namespace TestGraph
open Finset

variable {V E I : Type*} {P : E → Finset V} {A : I → Row E}

theorem countU_total [Fintype I] (A : I → Row E) :
    countU A false + countU A true = Fintype.card I := by
  simpa [countU] using card_filter_add_card_filter_not (s := (univ : Finset I))
    (fun i => A i none = false)

theorem row_tags [Fintype V] (g : Good P) (h : Valid P A) :
    ∃ z : I → V, Function.Surjective z ∧
      ∀ e u, ∃ r, z r ∈ P e ∧ A r none = u := by
  classical
  have hc := fun r => common_center g (h.1 r)
  let z : I → V := fun r => (hc r).choose
  have hz (r e) (ha : A r (some e) = true) : z r ∈ P e := (hc r).choose_spec e ha
  refine ⟨z, ?_, ?_⟩
  · intro v
    obtain ⟨e, f, hef, he, hf⟩ := g.degree v
    have hlegal : Extendible P (some e) (some f) true true :=
      ⟨star P v false, star_legal P v false, by simp [star, he], by simp [star, hf]⟩
    obtain ⟨r, h₁, h₂⟩ := h.2 (some e) (some f)
      (fun q => hef (Option.some.inj q)) true true hlegal
    exact ⟨r, single_meet g hef (hz r e h₁) (hz r f h₂) he hf⟩
  · intro e u
    have ok : Extendible P (some e) none true u :=
      (extendible_iff g (some e) none (by simp) true u).mpr id
    obtain ⟨r, h₁, h₂⟩ := h.2 (some e) none (by simp) true u ok
    exact ⟨r, hz r e h₁, h₂⟩

/-- The two available classes have sizes at least n minus the opposite row count.
If necessary, trim the larger class down to one more than the smaller. -/
theorem trim (L R : Finset V) (n s t : ℕ) (hL : n ≤ L.card + t)
    (hR : n ≤ R.card + s) :
    ∃ l r : Finset V, l ⊆ L ∧ r ⊆ R ∧ n + n ≤ s + t + (l.card + r.card) ∧
      (Within s t → Within l.card r.card) := by
  by_cases h : Within s t
  · unfold Within at h
    obtain ⟨l, hl, cl⟩ := exists_subset_card_eq (min_le_left L.card (R.card + 1))
    obtain ⟨r, hr, cr⟩ := exists_subset_card_eq (min_le_left R.card (L.card + 1))
    refine ⟨l, r, hl, hr, ?_, fun _ => ?_⟩
    · omega
    · unfold Within
      omega
  · exact ⟨L, R, Subset.rfl, Subset.rfl, by omega, fun p => (h p).elim⟩

variable [DecidableEq V]

def omitted [Fintype V] [Fintype I] (A : I → Row E) (z : I → V) (u : Bool) : Finset V :=
  univ \ (univ.filter fun r => A r none = u).image z

theorem omitted_bound [Fintype V] [Fintype I] (A : I → Row E) (z : I → V) (u : Bool) :
    Fintype.card V ≤ (omitted A z u).card + countU A u := by
  unfold omitted countU
  have h := card_sdiff_add_card_eq_card (subset_univ
    ((univ.filter fun r => A r none = u).image z))
  rw [card_univ] at h
  exact h.symm.le.trans (Nat.add_le_add_left card_image_le _)

theorem in_image [Fintype V] [Fintype I] (A : I → Row E) (z : I → V) (i : I) :
    z i ∉ omitted A z (A i none) := by
  exact fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)

theorem omitted_independent [Fintype V] [Fintype I] (g : Good P) {z : I → V}
    (hits : ∀ e u, ∃ r, z r ∈ P e ∧ A r none = u) (u : Bool)
    {e : E} {x y : V} (hx : x ∈ P e) (hy : y ∈ P e) (hne : x ≠ y)
    (ox : x ∈ omitted A z u) (oy : y ∈ omitted A z u) : False := by
  have he : ({x,y} : Finset V) = P e := eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [g.two, hne])
  obtain ⟨r, hr, hu⟩ := hits e u
  have hn := in_image A z r
  rw [hu] at hn
  rw [← he, mem_insert, mem_singleton] at hr
  exact hn (hr.elim (fun h => h.symm ▸ ox) (fun h => h.symm ▸ oy))

theorem lower [Fintype V] [Fintype I] (g : Good P) (h : Valid P A) :
    ∃ (D : Finset V) (c : V → Bool), Fintype.card V + D.card ≤ Fintype.card I ∧
      Proper P D c ∧ (Balanced A → EvenClasses D c) := by
  obtain ⟨z, onto, hits⟩ := row_tags g h
  obtain ⟨L, R, hl, hr, size, hb⟩ := trim _ _ _ _ _
    (omitted_bound A z true) (omitted_bound A z false)
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro v vl vr
    obtain ⟨i, rfl⟩ := onto v
    have hn := in_image A z i
    cases hu : A i none with
    | false => rw [hu] at hn; exact hn (hr vr)
    | true => rw [hu] at hn; exact hn (hl vl)
  let D := univ \ (L ∪ R)
  let c : V → Bool := fun v => decide (v ∈ R)
  have keep (x : V) : x ∉ D ↔ x ∈ L ∨ x ∈ R := by
    simp only [D, mem_sdiff, mem_univ, true_and, not_not, mem_union]
  have zero (x : V) : x ∉ D ∧ c x = false ↔ x ∈ L := by
    simp only [keep, c, decide_eq_false_iff_not]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.mp dis h⟩⟩
  have one (x : V) : x ∉ D ∧ c x = true ↔ x ∈ R := by
    simp only [keep, c, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Or.inr h, h⟩⟩
  refine ⟨D, c, ?_, ?_, ?_⟩
  · have hd : D.card + (L.card + R.card) = Fintype.card V := by
      have hh := card_sdiff_add_card_eq_card (subset_univ (L ∪ R))
      rw [card_union_of_disjoint dis, card_univ] at hh
      exact hh
    have htotal := countU_total A
    omega
  · intro e x y hx hy hne xk yk heq
    cases hx' : c x with
    | false =>
      exact omitted_independent g hits true hx hy hne (hl ((zero x).1 ⟨xk, hx'⟩))
        (hl ((zero y).1 ⟨yk, heq.symm.trans hx'⟩))
    | true =>
      exact omitted_independent g hits false hx hy hne (hr ((one x).1 ⟨xk, hx'⟩))
        (hr ((one y).1 ⟨yk, heq.symm.trans hx'⟩))
  · intro hbal
    have h₀ : (univ.filter fun v => v ∉ D ∧ c v = false) = L := by
      ext x
      simpa only [mem_filter, mem_univ, true_and] using zero x
    have h₁ : (univ.filter fun v => v ∉ D ∧ c v = true) = R := by
      ext x
      simpa only [mem_filter, mem_univ, true_and] using one x
    unfold EvenClasses classSize
    rw [h₀, h₁]
    exact hb hbal

end TestGraph
