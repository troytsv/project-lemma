module

public import Proof.Wings
public import Proof.Rail

@[expose] public section

namespace Thin.Cord.One
open ThinWrap Peel
open Fold (Leg col)

variable {r : Int}

/-- The translated odd-sum rectangle omits the last column. Its top
    neighbouring mark starts the path. The rest of that column goes to rail 0. -/
private theorem evenBand (hr : 3 ≤ r) (he : r%2 = 0) :
    Chain r 0 (cup (spot (0,2*r)) (dots 0 0 r (r+1) (2*r-1)))
      (mesh r 0 r (r+1) (2*r)) (0,2*r) (r-1,r+1) := by
  have block := oFull (r/2) (by omega)
  rw [show 2*(r/2) = r by omega] at block
  have moved : Rope (dots 0 0 r (r+1) (2*r-1)) (1,r-2+r+1) (r-1,0+r+1) := by
    refine block.transform (fun p => (p.1,p.2+r+1)) (fun p => (p.1,p.2-r-1)) ?_ ?_ ?_ ?_
    · intro p; apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro p; apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro p; simp only [cell,dots,box,same]; omega
    intro p q d; simp only [diag] at d ⊢; omega
  have strip : Rope (dots 0 0 r (r+1) (2*r-1)) (1,2*r-1) (r-1,r+1) := by
    refine moved.same (fun _ => Iff.rfl) ?_ ?_ <;> apply Prod.ext <;> dsimp only <;> first | rfl | omega
  have path : Rope (cup (spot (0,2*r)) (dots 0 0 r (r+1) (2*r-1)))
      (0,2*r) (r-1,r+1) := by
    refine (point (0,2*r)).join strip ?_ ?_
    · rintro ⟨x,y⟩; simp only [dots,box,Prod.mk.injEq]; omega
    simp only [diag]; omega
  refine ribbon path ?_ r
  rintro ⟨x,y⟩; simp only [cup,spot,dots,box,same,Prod.mk.injEq]; omega

/-- At even step the strip reaches the foot of rail 1 through the
    translated key. The other rail absorbs the unused even levels. -/
theorem evenWeft (hr : 3 ≤ r) (he : r%2 = 0) : Weft r 0 r (2*r) := by
  have left := adorned r 0 (2*r) 0 (2*r+1) 0 r (by omega) (.inl rfl)
    (by omega) (by omega) (by
      intro k hk
      refine ⟨?_,?_,?_⟩ <;> simp only [Leg,col] <;> split <;> omega)
  have right := rail r 0 r (r+1) 0 r (.inr rfl) (by omega)
  have across := right.bridge (evenBand hr he).reverse (r-1,-r)
    (by simp only [Leg,col]; split <;> omega)
    (by simp only [Leg,col]; split <;> omega)
    (by rintro ⟨x,y⟩; simp only [shaft,cup,spot,dots,box,Prod.mk.injEq]; omega)
    (by rintro ⟨x,y⟩; simp only [railKnots,mesh,box]; omega)
    (by simp only [railKnots]; omega)
    (by simp only [mesh,box]; omega)
  refine ⟨_,_,_,_,left,across,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩; simp only [jewels,shaft,cup,spot,dots,box,Prod.mk.injEq]; omega
  · rintro ⟨x,y⟩; simp only [hooks,cup,railKnots,spot,mesh,box,Prod.mk.injEq]; omega
  · rintro ⟨x,y⟩; simp only [cup,jewels,shaft,spot,dots,box,same,Prod.mk.injEq,flank]; omega
  rintro ⟨x,y⟩; simp only [cup,hooks,railKnots,spot,mesh,box,Prod.mk.injEq,outer]; omega

end Thin.Cord.One
