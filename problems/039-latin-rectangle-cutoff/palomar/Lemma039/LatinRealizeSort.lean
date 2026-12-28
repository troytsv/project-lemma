module

public import Lemma039.LatinRealizeBase

@[expose] public section

namespace LatinRealize
open Finset
noncomputable section
variable {n : ℕ}

private theorem step_irrefl (f : Fin n → ℝ) (c : Bool) (x : Fin n) :
    ¬ precedes f c x x := by
  simp [precedes]

private theorem step_trans {f : Fin n → ℝ} {c : Bool} {x y z : Fin n}
    (hxy : precedes f c x y) (hyz : precedes f c y z) : precedes f c x z := by
  rcases hxy with hx | ⟨ex, hx⟩ <;> rcases hyz with hy | ⟨ey, hy⟩
  · exact Or.inl (lt_trans hx hy)
  · exact Or.inl (lt_of_lt_of_eq hx ey)
  · exact Or.inl (lt_of_eq_of_lt ex hy)
  · refine Or.inr ⟨ex.trans ey, ?_⟩
    cases c <;> simp at hx hy ⊢
    · exact lt_trans hx hy
    · exact lt_trans hy hx

private theorem step_total (f : Fin n → ℝ) (c : Bool) {x y : Fin n} (h : x ≠ y) :
    precedes f c x y ∨ precedes f c y x := by
  rcases lt_trichotomy (f x) (f y) with hl | he | hg
  · exact Or.inl (Or.inl hl)
  · cases c
    · simpa [precedes, he] using (lt_or_gt_of_ne h)
    · simpa [precedes, he] using (lt_or_gt_of_ne h.symm)
  · exact Or.inr (Or.inl hg)

private theorem initial_iff_step {f : Fin n → ℝ} {c : Bool} {x y : Fin n} :
    x ∈ initial f c y ↔ precedes f c x y := by
  classical
  simp [initial]

theorem initial_bound (f : Fin n → ℝ) (c : Bool) (x : Fin n) :
    (initial f c x).card < n := by
  have h : initial f c x ⊂ univ := by
    refine ⟨subset_univ _, fun bad => ?_⟩
    exact step_irrefl f c x (initial_iff_step.mp (bad (mem_univ x)))
  simpa using card_lt_card h

private theorem initial_growth {f : Fin n → ℝ} {c : Bool} {x y : Fin n}
    (h : precedes f c x y) : (initial f c x).card < (initial f c y).card := by
  apply card_lt_card
  refine ⟨fun z hz => initial_iff_step.mpr (step_trans (initial_iff_step.mp hz) h), ?_⟩
  intro bad
  exact step_irrefl f c x (initial_iff_step.mp (bad (initial_iff_step.mpr h)))

def position (f : Fin n → ℝ) (c : Bool) (x : Fin n) : Fin n :=
  ⟨(initial f c x).card, initial_bound f c x⟩

theorem position_injective (f : Fin n → ℝ) (c : Bool) :
    Function.Injective (position f c) := by
  intro x y h
  have e : (initial f c x).card = (initial f c y).card := congrArg Fin.val h
  by_contra hne
  rcases step_total f c hne with hxy | hyx
  · exact (initial_growth hxy).ne e
  · exact (initial_growth hyx).ne e.symm

/-- Rank by key, reversing the order within every tie when the bit is true. -/
def layout (f : Fin n → ℝ) (c : Bool) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (position_injective f c))

theorem layout_val (f : Fin n → ℝ) (c : Bool) (x : Fin n) :
    (layout f c x).val = (initial f c x).card := rfl

theorem layout_lt {f : Fin n → ℝ} {x y : Fin n} (c : Bool) (h : f x < f y) :
    layout f c x < layout f c y :=
  initial_growth (f := f) (c := c) (x := x) (y := y) (Or.inl h)

end
end LatinRealize
