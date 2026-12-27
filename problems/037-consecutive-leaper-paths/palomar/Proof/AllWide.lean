module

public import Proof.Arc
public import Proof.Single

@[expose] public section

namespace Thin
open Zebra

/-- Both kinds of actual input for the transfer exist throughout the
    finite window, with no congruence or parity assumption. -/
theorem complete_seeds {r n : ℕ} (hr : 3≤r) (hl : 4*r+2<n) (hu : n<8*r+4) :
    TwoLists r n ∧ ClosedSeed r n := by
  by_cases h : n=4*r+3
  · rw [h]; exact Plus.single hr
  exact Wide.arc hr (by omega) hu

/-- Exact maximum path and cycle sizes on every wide rectangle,
    with an arbitrary ordered middle jump at its forced position. -/
theorem all_wide {r n : ℕ} (hr : 3≤r) (hn : 4*r+2≤n) : Sharp r n :=
  window hr (fun _ h l => complete_seeds hr h l) hn

/-- A full description of which ordered pair and tail visit can occur
    inside the middle band on a longest path. Rows and columns start
    at zero. The visits, including k, are counted starting at one. -/
theorem wide_positions {r n : ℕ} (hr : 3≤r) (hn : 4*r+2≤n)
    (x y : Cell (3*r+1) n) (mx : Middle x) (my : Middle y) (k : ℕ) :
    (∃ f : Fin (2*(r+1)*n) → Cell (3*r+1) n, IsPath (Leap r) f ∧
      ∃ i j, i.val+1=k ∧ j.val=k ∧ f i=x ∧ f j=y) ↔
    ((x.1.val=r ∧ y.1.val=2*r) ∨ (x.1.val=2*r ∧ y.1.val=r)) ∧
    Gap x.2.val y.2.val (r+1) ∧ k=portion r n (tone x) := by
  constructor
  · rintro ⟨f,p,i,j,l,d,rfl,rfl⟩
    have step := p.2 i j (d.trans l.symm)
    have pos := place_of_jump hr (by omega) p rfl i j (d.trans l.symm) mx my
    refine ⟨?_,?_,l.symm.trans pos⟩
    all_goals unfold Leap Gap at step; unfold Middle at mx my
    · omega
    unfold Gap; omega
  rintro ⟨e,h,rfl⟩
  have jump : Leap r x y := .inl ⟨by unfold Gap; omega,h⟩
  obtain ⟨f,p,i,j,u,v,w,z⟩ := (all_wide hr hn).2.2 x y mx my jump
  exact ⟨f,p,i,j,u,v.trans u,w,z⟩

end Thin
