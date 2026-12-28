module

public import Lemma040.Balanced

@[expose] public section

namespace Cov.PreJoin
open Road

/-- Addresses are consecutive in leaf order, starting at `lo`. -/
def aligned (lo : Nat) : Tree → Bool
  | .leaf k _ => decide (k = lo)
  | .fork k l r => decide (k = lo + l.count) && (aligned lo l && aligned k r)

theorem aligned_fork {lo k : Nat} {l r : Tree} (pivot : k = lo + l.count)
    (left : aligned lo l = true) (right : aligned k r = true) :
    aligned lo (.fork k l r) = true := by
  simp only [aligned, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨pivot, left, right⟩

/-- This includes misses beyond the final row. -/
theorem seek {lo : Nat} {s : Tree} (h : aligned lo s = true) (i : Nat) :
    s.find (lo + i) = s.rows[i]? := by
  induction s generalizing lo i with
  | leaf k a =>
    simp only [aligned, decide_eq_true_eq] at h
    have atLeaf : lo + i = k ↔ i = 0 := by omega
    simp only [Tree.find, Tree.rows, List.getElem?_singleton, atLeaf]
  | fork k l r ihl ihr =>
    simp only [aligned, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨pivot, left, right⟩ := h
    rw [Tree.find, Tree.rows, List.getElem?_append, Tree.length]
    by_cases hi : i < l.count
    · rw [ite_eq_left hi, ite_eq_left (show lo + i < k by omega)]
      exact ihl left i
    · rw [ite_eq_right hi, ite_eq_right (show ¬ lo + i < k by omega)]
      rw [show lo + i = k + (i - l.count) by omega]
      exact ihr right (i - l.count)

theorem origin {s : Tree} (h : aligned 0 s = true) (i : Nat) :
    s.find i = s.rows[i]? := by
  simpa only [Nat.zero_add] using seek h i

end Cov.PreJoin
