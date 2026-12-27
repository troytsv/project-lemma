module

public import Proof.PlusTwo
public import Proof.FirstWidth
public import Proof.Gain

@[expose] public section
namespace Thin

def attainedMax (P : ℕ → Prop) (t : ℕ) := P t ∧ ∀ u, P u → u≤t
def rectanglePath (r n : ℕ) :=
  if threshold r ≤ n then 2*(r+1)*n else 2*(r+1)*n-1

def exactAt (r h n p c : ℕ) :=
  attainedMax (OpenAt r h n) p ∧ attainedMax (ClosedAt r h n) c

theorem exactAt.swap {r h n p c : ℕ} (e : exactAt r h n p c) : exactAt r n h p c :=
  ⟨⟨open_flip.mp e.1.1,fun _ g => e.1.2 _ (open_flip.mpr g)⟩,
    ⟨closed_flip.mp e.2.1,fun _ g => e.2.2 _ (closed_flip.mpr g)⟩⟩

theorem rectangle_cycle {r n : ℕ} (hr : 3≤r) (hn : 3*r+1<n) :
    ClosedAt r (3*r+1) n (2*(r+1)*n-2) := by
  by_cases first : n=3*r+2
  · exact Cord.plus_one hr first
  by_cases second : n=3*r+3
  · exact Cord.plus_two hr second
  exact (rectangle hr (by omega)).2.1.1

/-- The exact path and cycle maxima on every nonsquare, with no
    qualification on parity or on the width modulo a period. -/
theorem nonsquare {r n : ℕ} (hr : 3≤r) (hn : 3*r+1<n) :
    exactAt r (3*r+1) n (rectanglePath r n) (2*(r+1)*n-2) := by
  have ring := rectangle_cycle hr hn
  have full := full_nonsquare hr hn
  refine ⟨⟨?_,?_⟩,⟨ring,fun _ c => by have := closed_bound hr (by omega) c;omega⟩⟩
  · unfold rectanglePath
    split
    · exact full.mpr (by assumption)
    exact cycle_gain hr (by omega) ring
  intro t p
  have cap := open_bound hr (by omega) p
  unfold rectanglePath
  split
  · exact cap
  next h =>
    have ne : t≠2*(r+1)*n := by
      intro f; rw [f] at p; exact h (full.mp p)
    omega

end Thin
