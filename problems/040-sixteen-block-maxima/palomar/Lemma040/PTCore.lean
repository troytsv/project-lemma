module

public import Lemma040.PSMain

@[expose] public section

namespace Capacity16.Pencil7.Branch
open Pay Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A fork tests whether the exact mask is a member of the original support.
    Its left and right subtrees are for absence and presence respectively. -/
inductive Tree where
  | leaf (p : Price)
  | fork (m : Nat) (absent present : Tree)

/-- Finitely many required masks. Count each just once in the reserve. -/
def keep (yes : List Nat) : Family := family (masks ++ yes)

def strict (p : Price) (J : Family) : Bool :=
  decide (24*p.S + 4*p.T + J.card*p.d < 82*p.d + J.sum p.bill)

def valid : Tree → List Nat → List Nat → Bool
  | .leaf p, yes, no => accept p yes no && strict p (keep yes)
  | .fork m a b, yes, no => valid a yes (m :: no) && valid b (m :: yes) no

/-- Build a larger verified tree without repeating arithmetic in a single reduction. -/
theorem fork_ok {m : Nat} {a b : Tree} {yes no : List Nat}
    (l : valid a yes (m :: no) = true) (r : valid b (m :: yes) no = true) :
    valid (.fork m a b) yes no = true := by
  rw [valid, l, r, Bool.and_self]

private theorem listed {X : Mask} {xs : List Nat} :
    X ∈ family xs ↔ ∃ j ∈ xs, cells j = X := by
  rw [family,List.mem_toFinset,List.mem_map]

private theorem includes {B : Family} {m : Nat} {yes : List Nat}
    (old : family yes ⊆ B) (more : cells m ∈ B) : family (m :: yes) ⊆ B := by
  intro X h
  obtain ⟨j,hj,rfl⟩ := listed.mp h
  rcases List.mem_cons.mp hj with rfl|u
  · exact more
  · exact old (listed.mpr ⟨j,u,rfl⟩)

variable {k v r : Nat} {B : Family} {u : Mask → Nat}

/-- Only memberships actually supplied by the path and the normalized grid
    are used for the reserve. Presence implies a hit by pairwise intersection. -/
theorem funded {yes no : List Nat} (n : Normal k v r B u)
    (h : family yes ⊆ B) (z : ∀ m ∈ no, cells m ∉ B) :
    Applies B yes no ∧ keep yes ⊆ B := by
  refine ⟨⟨?_,z⟩,?_⟩
  · intro X hx m hm
    exact n.wt.meet X hx _ (h (listed.mpr ⟨m,hm,rfl⟩))
  · intro X hx
    obtain ⟨m,hm,rfl⟩ := listed.mp (show X ∈ family (masks ++ yes) from hx)
    rcases List.mem_append.mp hm with left|right
    · obtain ⟨j,hj,rfl⟩ := from_list left
      exact (present n hj).1
    · exact h (listed.mpr ⟨m,right,rfl⟩)

/-- Every actual family follows a checked path. No change in the weights or
    the family is made at a fork, even if a proper superset occurs. -/
theorem reject (n : Normal k v r B u) (t : Tree) {yes no : List Nat}
    (h : family yes ⊆ B) (z : ∀ m ∈ no, cells m ∉ B)
    (ok : valid t yes no = true) :
    ¬ ((v = 65 ∧ k = 19) ∨ (v = 82 ∧ k = 24)) := by
  induction t generalizing yes no with
  | leaf p =>
    rw [valid,Bool.and_eq_true,strict,decide_eq_true_eq] at ok
    obtain ⟨ap,sub⟩ := funded n h z
    exact fun target => (not_le_of_gt ok.2) (at_small n ap ok.1 sub target)
  | fork m a b left right =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases actual : cells m ∈ B
    · exact right (includes h actual) z ok.2
    · refine left h ?_ ok.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl|more
      · exact actual
      · exact z j more

end Capacity16.Pencil7.Branch
