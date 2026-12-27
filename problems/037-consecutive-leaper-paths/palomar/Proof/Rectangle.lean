module

public import Proof.AllWide
public import Proof.Inlet
public import Proof.Junction13
public import Proof.Junction16
public import Proof.Junction17
public import Proof.Junction19
public import Proof.Junction20
public import Proof.Junction21

@[expose] public section

namespace Thin
open Zebra

theorem corridor {r n : ℕ} (hr : 3≤r) (lo : 3*r+4≤n) (hi : n≤4*r+1) :
    TwoLists r n ∧ ClosedSeed r n := by
  by_cases large : 6≤r
  · exact Fold.inlet large lo hi
  rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl
  · rw [show n=13 by omega];exact Junction13.seeds
  · rcases (show n=16 ∨ n=17 by omega) with rfl|rfl
    · exact Junction16.seeds
    exact Junction17.seeds
  rcases (show n=19 ∨ n=20 ∨ n=21 by omega) with rfl|rfl|rfl
  · exact Junction19.seeds
  · exact Junction20.seeds
  exact Junction21.seeds

/-- With three extra columns the counting bounds are attained.
The internal jump may be prescribed in either direction. -/
theorem rectangle {r n : ℕ} (hr : 3≤r) (hn : 3*r+4≤n) : Sharp r n := by
  by_cases w : 4*r+2≤n
  · exact all_wide hr w
  have e := corridor hr hn (by omega)
  exact from_seed hr (by omega) e.1 e.2 0 (t:=0) (by omega)

/-- A full description of which ordered pair and tail visit can occur
    inside the middle band on a longest path. Rows and columns start
    at zero. The visits, including k, are counted starting at one. -/
theorem rectangle_positions {r n : ℕ} (hr : 3≤r) (hn : 3*r+4≤n)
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
  obtain ⟨f,p,i,j,u,v,w,z⟩ := (rectangle hr hn).2.2 x y mx my jump
  exact ⟨f,p,i,j,u,v.trans u,w,z⟩

end Thin

