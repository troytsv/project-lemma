module

public import Proof.DiamondLine
public import Proof.Rail
public import Proof.Ribbon

@[expose] public section

namespace Thin.Cord.Two
open Fold ThinWrap

-- The even-row sites of the square give the central marks. The odd-row
-- sites give keys, with one exposed at the lower left of the square.
private theorem squareOne {r : Int} (hr : 4 ≤ r) :
    Strand r 1 (box 0 r 1 r) (box 0 (r-1) 1 (r+1)) (.inl (0,1)) (.inr (r-1,1)) := by
  have D := (diamondLine r 1 (Peel.sFull r (by omega)) (fun _ h => h.2.2.2.2)).clear
  refine D.change ?_ ?_ ?_ ?_
  · intro p
    simp only [Loss.H,box]
    omega
  · intro p
    simp only [Loss.Vsite,box]
    omega
  · exact inkH (0,1)
  · have e : (2*r-1,0) = Loss.Vsite (r-1,1) := by
      apply Prod.ext <;> simp only [Loss.Vsite] <;> omega
    exact (congrArg ink e).trans (inkV _)

-- Translate the odd-sum rectangle beyond the two rails. Its keys have
-- second coordinates from 2-r to -1, leaving 1-r for the last bridge.
private theorem stripOne {r : Int} (hr : 4 ≤ r) (he : r%2=0) :
    Chain r 1 (dots 1 0 r (r+2) (2*r)) (mesh r 0 r (r+2) (2*r)) (1,2*r) (r-1,r+2) := by
  have moved : Peel.Rope (dots 1 0 r (r+2) (2*r))
      (1,2*(r/2)-2+r+2) (2*(r/2)-1,0+r+2) := by
    refine (Peel.oFull (r/2) (by omega)).transform (fun p => (p.1,p.2+r+2))
      (fun p => (p.1,p.2-r-2)) ?_ ?_ ?_ ?_
    · intro p
      apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro p
      apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro p
      simp only [cell,dots,box,same]
      omega
    · intro p q d
      simp only [diag] at d ⊢
      omega
  have line : Peel.Rope (dots 1 0 r (r+2) (2*r)) (1,2*r) (r-1,r+2) :=
    moved.same (fun _ => Iff.rfl) (by apply Prod.ext <;> omega) (by apply Prod.ext <;> omega)
  exact ribbon line (fun _ h => h) r

theorem evenOne {r : Int} (hr : 4 ≤ r) (he : r%2=0) :
    Chain r 1 (Gnd r (r+2) 1) (Key r (r+2)) (0,1) (0,r+1) := by
  have left := (rail r 1 0 0 0 r (Or.inl rfl) (by omega)).reverse
  have right := (rail r 1 (r+1) (r+2) 0 r (Or.inr (by omega)) (by omega)).reverse
  have exposed : Leg r 1 (r,0) (r-1,1) := shortLeg (by omega) (by omega) (Or.inr rfl)
  have firstArc := (squareOne hr).glue left exposed
    (by intro p hp hq; simp only [box,shaft] at hp hq; omega)
    (by intro p hp hq; simp only [box,railKnots] at hp hq; omega)
  have middle := firstArc.bridge (stripOne hr he) (0,2*r+1)
    (by simp only [Leg,col]; split <;> omega)
    (by simp only [Leg,col]; split <;> omega)
    (by intro p hp hq; simp only [cup,box,shaft,dots] at hp hq; omega)
    (by intro p hp hq; simp only [cup,box,railKnots,mesh] at hp hq; omega)
    (by simp only [cup,box,railKnots]; omega)
    (by simp only [mesh,box]; omega)
  have both := middle.bridge right (r-1,1-r)
    (by simp only [Leg,col]; split <;> omega)
    (by simp only [Leg,col]; split <;> omega)
    (by intro p hp hq; simp only [cup,box,shaft,dots] at hp hq; omega)
    (by rintro ⟨x,y⟩; simp only [cup,box,railKnots,mesh,spot,Prod.mk.injEq]; omega)
    (by simp only [cup,box,railKnots,mesh,spot,Prod.mk.injEq]; omega)
    (by simp only [railKnots]; omega)
  refine both.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩
    simp only [cup,box,shaft,dots,same,Gnd]
    omega
  · rintro ⟨x,y⟩
    simp only [cup,box,railKnots,mesh,spot,Prod.mk.injEq,Key]
    omega

end Thin.Cord.Two
