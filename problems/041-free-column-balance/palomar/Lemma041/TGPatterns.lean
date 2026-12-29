module

public import Lemma041.TGGeometry

@[expose] public section

/-! Reducedness is tested on actual legal rows. -/

namespace TestGraph
open Finset

variable {V E : Type*} {P : E → Finset V}

theorem star_legal [DecidableEq V] (P : E → Finset V) (x : V) (u : Bool) :
    Legal P (star P x u) := by
  intro e f _ he hf
  exact ⟨x, of_decide_eq_true he, of_decide_eq_true hf⟩

theorem permitted {i j : Option E} (hij : i ≠ j) {a b : Bool}
    (h : Extendible P i j a b) : ¬ Forbidden P i j a b := by
  rintro hbad
  obtain ⟨r, hr, rfl, rfl⟩ := h
  cases i with
  | none => exact hbad
  | some e =>
    cases j with
    | none => exact hbad
    | some f =>
      obtain ⟨he, hf, hd⟩ := hbad
      exact not_disjoint_iff.mpr (hr e f (fun h => hij (congrArg some h)) he hf) hd

variable [Fintype V]

theorem edge_pattern [DecidableEq V] (g : Good P) {e f : E} (hne : e ≠ f) {a b : Bool}
    (ok : ¬ Forbidden P (some e) (some f) a b) :
    ∃ x : V, decide (x ∈ P e) = a ∧ decide (x ∈ P f) = b := by
  cases a <;> cases b
  · obtain ⟨x, he, hf⟩ := outside g e f
    exact ⟨x, by simp [he], by simp [hf]⟩
  · obtain ⟨x, hf, he⟩ := private_end g (Ne.symm hne)
    exact ⟨x, by simp [he], by simp [hf]⟩
  · obtain ⟨x, he, hf⟩ := private_end g hne
    exact ⟨x, by simp [he], by simp [hf]⟩
  · obtain ⟨x, he, hf⟩ := not_disjoint_iff.mp (show ¬ Disjoint (P e) (P f) from
      fun h => ok ⟨rfl, rfl, h⟩)
    exact ⟨x, by simp [he], by simp [hf]⟩

theorem one_edge [DecidableEq V] (g : Good P) (e : E) (a : Bool) :
    ∃ x : V, decide (x ∈ P e) = a := by
  cases a
  · obtain ⟨x, he, _⟩ := outside g e e
    exact ⟨x, by simp [he]⟩
  · obtain ⟨x, _, _, he, _⟩ := endpoints g e
    exact ⟨x, by simp [he]⟩

theorem extendible_iff (g : Good P) (i j : Option E) (hij : i ≠ j) (a b : Bool) :
    Extendible P i j a b ↔ ¬ Forbidden P i j a b := by
  classical
  refine ⟨permitted hij, ?_⟩
  intro ok
  match i, j with
  | none, none => exact (hij rfl).elim
  | some e, none =>
    obtain ⟨x, h⟩ := one_edge g e a
    exact ⟨star P x b, star_legal P x b, h, rfl⟩
  | none, some f =>
    obtain ⟨x, h⟩ := one_edge g f b
    exact ⟨star P x a, star_legal P x a, rfl, h⟩
  | some e, some f =>
    obtain ⟨x, he, hf⟩ := edge_pattern g (fun h => hij (congrArg some h)) ok
    exact ⟨star P x false, star_legal P x false, he, hf⟩

theorem free_iff (g : Good P) (i : Option E) : Free P i ↔ i = none := by
  constructor
  · intro h
    cases i with
    | none => rfl
    | some e =>
      obtain ⟨f, hfe, hd⟩ := apart g e
      have he : some e ≠ some f := fun w => hfe (Option.some.inj w).symm
      exact (permitted he (h (some f) he true true) ⟨rfl, rfl, hd⟩).elim
  · rintro rfl j hj a b
    exact (extendible_iff g none j hj a b).2 id

theorem reduced (g : Good P) : Reduced P := by
  classical
  constructor
  · intro i a
    cases i with
    | none =>
      have h : 0 < (univ : Finset V).card := by
        rw [card_univ]
        exact lt_of_lt_of_le (by decide : 0 < 5) g.many
      obtain ⟨x, _⟩ := card_pos.mp h
      exact ⟨star P x a, star_legal P x a, rfl⟩
    | some e =>
      obtain ⟨x, he⟩ := one_edge g e a
      exact ⟨star P x false, star_legal P x false, he⟩
  · intro i j h a b c d hab hcd
    have p := Classical.byContradiction (fun hn => hab ((extendible_iff g i j h a b).mpr hn))
    have q := Classical.byContradiction (fun hn => hcd ((extendible_iff g i j h c d).mpr hn))
    cases i <;> cases j <;> simp only [Forbidden] at p q
    exact ⟨p.1.trans q.1.symm, p.2.1.trans q.2.1.symm⟩

end TestGraph
