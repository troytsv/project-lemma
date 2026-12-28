module

public import Lemma040.Plane
public import Lemma040.Dual
public import Lemma040.Rename

@[expose] public section

namespace Cov

/-- The primal condition is checked on ALL rows, even those of weight zero.
    The scale s clears denominators. -/
def Covers (p q : Nat) (A : List Nat) (B : List (List Nat)) : Prop :=
  ∀ x, Good A x → ∀ (w : Nat → Nat) (s : Nat),
    Primal (x :: A) w s → p*s < q * ((x :: A).map w).sum →
    ∃ T ∈ B, Renamed (x :: A) T

/-- Either the column inequalities give a concrete universal upper bound or
    one common permutation maps the entire augmented family to an actual target. -/
def Routes (p q : Nat) (A : List Nat) (B : List (List Nat)) : Prop :=
  ∀ x, Good A x →
    (∃ d ys, dual p q (x :: A) d ys = true) ∨ ∃ T ∈ B, Renamed (x :: A) T

theorem Routes.covers {p q A B} (h : Routes p q A B) : Covers p q A B := by
  intro x gx w s hw strict
  rcases h x gx with ⟨_, _, bound⟩ | target
  · exact False.elim (Nat.not_lt_of_le (dual_sound bound w s hw) strict)
  · exact target

structure Row where
  x : Nat
  key : Nat
  data : List Nat

def reaches (A : List Nat) (cuts images : List Row) : Bool :=
  includes A (cuts.map Row.x ++ images.map Row.x)

def check (p q : Nat) (A : List Nat) (cuts images : List Row) : Bool :=
  reaches A cuts images &&
    (cuts.all (fun c => dual p q (c.x :: A) c.key c.data) &&
     images.all (fun c => renameOK c.key (c.x :: A) c.data))

theorem sound {p q : Nat} {A : List Nat} {cuts images : List Row}
    (h : check p q A cuts images = true) : Routes p q A (images.map Row.data) := by
  intro x gx
  obtain ⟨cover, e⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨prune, rename⟩ := Bool.and_eq_true_iff.mp e
  have mem := includes_sound (xs := cuts.map Row.x ++ images.map Row.x) cover x gx
  rcases List.mem_append.mp mem with hcut | himage
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcut
    exact Or.inl ⟨c.key, c.data, List.all_eq_true.mp prune c hc⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp himage
    exact Or.inr ⟨c.data, List.mem_map.mpr ⟨c, hc, rfl⟩, rename_sound
      (List.all_eq_true.mp rename c hc)⟩

/-- A batch is indexed by the *specified* parents. A missing prefix row
    must not silently shorten the claim. -/
def Across (p q : Nat) (parents : List (List Nat)) (B : List (List Nat)) : Prop :=
  ∀ A ∈ parents, Covers p q A B

theorem batchNil (p q : Nat) : Across p q [] [] := by
  intro _ h
  contradiction

theorem batchStep {p q A B parents goals} (one : Routes p q A B)
    (rest : Across p q parents goals) : Across p q (A :: parents) (B ++ goals) := by
  intro X mem x gx w s hw strict
  rcases List.mem_cons.mp mem with eq | later
  · subst X
    obtain ⟨T, ht, rename⟩ := one.covers x gx w s hw strict
    exact ⟨T, List.mem_append.mpr (Or.inl ht), rename⟩
  · obtain ⟨T, ht, rename⟩ := rest X later x gx w s hw strict
    exact ⟨T, List.mem_append.mpr (Or.inr ht), rename⟩

end Cov
