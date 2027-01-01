import PairEnd

/-!
Terminal links at label 0 of the two eight-label inputs. The families
below list all six uncovered rows in each case, including the anchor.
-/

namespace SimpleLeave.PairEndCases

open Finset

def points : Finset ℕ := range 8
def root : Finset ℕ := {0}

def triangles : Family ℕ :=
  {{0,1,2}, {0,1,3}, {0,2,3}, {0,1,4}, {0,1,5}, {0,4,5}}

def sixCycle : Family ℕ :=
  {{0,1,3}, {0,2,3}, {0,2,6}, {0,4,6}, {0,4,5}, {0,1,5}}

private theorem at_vertex (E : Family ℕ) (x : ℕ)
    (fit : ∀ T ∈ E, T ⊆ points ∧ root ⊆ T ∧ T.card = 3)
    (mass : E.card = 6)
    (even : ∀ y ∈ points \ root, 2 ∣ (star E y).card)
    (hx : x ∈ points \ root) (deg : (star E x).card = 2) :
    (∃! C, Solves points root 3 2 2 E C) ↔ faces (pairBlock points root E x) root 2 ⊆ E := by
  have size : root.card + 2 = 3 := by decide
  have rows : E ⊆ faces points root 2 := by
    intro T ht
    obtain ⟨tv, at', ct⟩ := fit T ht
    exact mem_faces.mpr ⟨tv, at', ct.trans size.symm⟩
  have divs : Checks points root 3 2 1 E := by
    intro i lo hi
    have eq : i = 1 := by omega
    subst i
    intro I hI
    obtain ⟨iv, ai, ci⟩ := mem_faces.mp hI
    obtain ⟨y, ya, eqI⟩ := exists_eq_insert_iff.mpr ⟨ai, ci.symm⟩
    rw [← eqI] at iv ⊢
    change (2 : ℕ).choose 1 ∣ load E (insert y root)
    rw [load_insert rows, Nat.choose_one_right]
    exact even y (mem_sdiff.mpr ⟨(insert_subset_iff.mp iv).1, ya⟩)
  exact pair_end (V := points) (A := root) (k := 3) (by decide) (by decide) rows
    (mass.trans (by decide)) divs hx deg

/-- The common free vertex has degree four. Points 2 and 4 select
different cliques, each containing that common vertex. -/
theorem meeting :
    (star triangles 1).card = 4 ∧
    pairBlock points root triangles 2 = {0,1,2,3} ∧
    pairBlock points root triangles 4 = {0,1,4,5} ∧
    ∃! C, Solves points root 3 2 2 triangles C := by
  have label : pairBlock points root triangles 2 = {0,1,2,3} := by decide
  refine ⟨by decide, label, by decide, ?_⟩
  apply (at_vertex triangles 2 (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
  rw [label]
  decide

/-- The six-cycle has the right degrees but the two neighbors of 1
are not adjacent. This excludes even a non-unique split. -/
theorem cycle_failure :
    pairBlock points root sixCycle 1 = {0,1,3,5} ∧
    ¬ ∃ C, Solves points root 3 2 2 sixCycle C := by
  have label : pairBlock points root sixCycle 1 = {0,1,3,5} := by decide
  refine ⟨label, ?_⟩
  rintro ⟨C, s⟩
  have split : ∃! D, Solves points root 3 2 2 sixCycle D :=
    ⟨C, s, fun _ h => unique (show 2 ≤ (3 : ℕ) by decide) (le_refl 2) h s⟩
  have test := (at_vertex sixCycle 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp split
  rw [label] at test
  have absent : ({0,3,5} : Finset ℕ) ∉ sixCycle := by decide
  have needed : ({0,3,5} : Finset ℕ) ∈ faces {0,1,3,5} root 2 :=
    mem_faces.mpr ⟨by decide, by decide, by decide⟩
  exact absent (test needed)

/-- Dropping the degree test would admit an empty family of pairs
at an isolate of the same negative instance. -/
theorem isolate :
    (star sixCycle 7).card = 0 ∧ pairBlock points root sixCycle 7 = {0,7} ∧
      faces (pairBlock points root sixCycle 7) root 2 ⊆ sixCycle := by
  have label : pairBlock points root sixCycle 7 = {0,7} := by decide
  refine ⟨by decide, label, ?_⟩
  rw [label]
  decide

end SimpleLeave.PairEndCases
