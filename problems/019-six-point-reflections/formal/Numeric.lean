import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

namespace Prime019

def residue (p a b : ℕ) : ℕ := (2 * a + p - b) % p

def badAP (p : ℕ) (xs : List ℕ) : Bool :=
  xs.any fun a => xs.any fun b => (a != b) && xs.contains (residue p a b)

def values (p : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun a => xs.map (residue p a)

def valueCount (p : ℕ) (xs : List ℕ) : ℕ := (values p xs).toFinset.card

def tails (p : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k+1, start => (List.range' start (p - start)).flatMap fun a =>
      (tails p k (a+1)).map (a :: ·)

/-- Increasing in-range lists occur in the finite enumeration. -/
theorem mem_tails {p : ℕ} (xs : List ℕ) (start : ℕ) (hs : xs.Pairwise (· < ·))
    (hb : ∀ a ∈ xs, start ≤ a ∧ a < p) : xs ∈ tails p xs.length start := by
  induction xs generalizing start with
  | nil => simp [tails]
  | cons a xs ih =>
    obtain ⟨hax, hxs⟩ := List.pairwise_cons.mp hs
    have ha := hb a (List.mem_cons_self)
    simp only [List.length_cons, tails, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    refine ⟨a, ⟨ha.1, by omega⟩, xs, ?_, rfl⟩
    refine ih (a+1) hxs fun b hmem => ⟨hax b hmem, ?_⟩
    exact (hb b (List.mem_cons_of_mem a hmem)).2

end Prime019
