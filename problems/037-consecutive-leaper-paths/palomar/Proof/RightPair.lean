/- The two transverse rows on each side of a four-level block are joined
   through rail 1. Only the last block at r≡3 uses the southeast corner. -/
module

public import Proof.Cross

@[expose] public section
namespace Thin.Cord.Two
open Fold

def trans (r h : Int) := dots 0 h (h+1) (r+2) (2*r)
def fibres (r h : Int) := mesh r h (h+1) (r+2) (2*r)
def fed (r h : Int) (p : Dot) :=
  shaft (r+1) h (h+3) p ∨ (h+3=r ∧ p=(r,r))
def feeds (r h : Int) (q : Dot) :=
  railKnots (r+2) h (h+2) q ∨
    (h+3<r ∧ q=(h+2,r+2)) ∨ (h+3=r ∧ q.1=r-1 ∧ (q.2= -r ∨ q.2=r+1))

variable {r h : Int}

theorem transverse (hr : 3≤r) (odd : r%2=1) (e : h%2=0) :
    Chain r 0 (trans r h) (fibres r h) (h,2*r) (h+1,r+2) := by
  have b : ThinWrap.Peel.Rope (trans r h) (h+1,r+2) (h,2*r) := by
    apply flatDots <;> simp only [dots,box,same] <;> omega
  exact ribbon b.reverse (fun _ g => g) r

theorem sideRun (hr : 3≤r) (odd : r%2=1) (z : h+3≤r) :
    Chain r 0 (fed r h) (feeds r h) (h,r+1) (h+3,r+1) := by
  by_cases top : h+3=r
  · have a := rail r 0 (r+1) (r+2) h (h+2) (.inr (by omega)) (by omega)
    have b := a.bridge (Strand.mark (r,r)) (r-1,-r)
      (by simp only [Leg,col];split <;> omega)
      (by simp only [Leg,col];split <;> omega)
      (by rintro ⟨x,y⟩;simp only [shaft,spot,Prod.mk.injEq];omega)
      (fun _ _ e => False.elim e) (by simp only [railKnots];omega) (fun e => e)
    have c := b.bridge (Strand.mark (h+3,r+1)) (r-1,r+1)
      (by simp only [Leg,col];split <;> omega)
      (by simp only [Leg,col];split <;> omega)
      (by rintro ⟨x,y⟩;simp only [cup,shaft,spot,Prod.mk.injEq];omega)
      (fun _ _ e => False.elim e)
      (by simp only [cup,railKnots,spot,noneAt,Prod.mk.injEq,or_false];omega) (fun e => e)
    refine c.change ?_ ?_ rfl rfl
    · rintro ⟨x,y⟩;simp only [cup,spot,shaft,Prod.mk.injEq,fed];omega
    rintro ⟨x,y⟩;simp only [cup,spot,Prod.mk.injEq,feeds,railKnots,noneAt,or_false];omega
  have a := rail r 0 (r+1) (r+2) h (h+3) (.inr (by omega)) (by omega)
  refine a.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩;simp only [fed,shaft,Prod.mk.injEq];omega
  rintro ⟨x,y⟩;simp only [feeds,railKnots,Prod.mk.injEq];omega

def slab (r h : Int) (p : Dot) :=
  fed r h p ∨ dots 0 h (h+3) (r+2) (2*r) p
def slabKeys (r h : Int) (q : Dot) :=
  h≤q.1 ∧ q.1≤h+3 ∧ q.1<r ∧ (q.2=r+2 ∨ 1-r≤q.2 ∧ q.2≤ -1 ∨
    h+3=r ∧ q.1=r-1 ∧ (q.2= -r ∨ q.2=r+1))

/-- Two transverse paths joined on the right, with one exposed end on
    the left of each pair of levels. -/
theorem paired (hr : 3≤r) (odd : r%2=1) (z : h+3≤r) (e : h%2=0) :
    Chain r 0 (slab r h) (slabKeys r h) (h,2*r) (h+2,2*r) := by
  have L := (transverse hr odd e).bridge (sideRun hr odd z) (h,1-r)
    (by simp only [Leg,col];split <;> omega)
    (by simp only [Leg,col];split <;> omega)
    (by rintro ⟨i,j⟩;simp only [trans,dots,box,fed,shaft,Prod.mk.injEq];omega)
    (by rintro ⟨i,j⟩;simp only [fibres,mesh,box,feeds,railKnots,Prod.mk.injEq];omega)
    (by simp only [fibres,mesh,box];omega)
    (by simp only [feeds,railKnots,Prod.mk.injEq];omega)
  let k := min (h+3) (r-1)
  have G := L.bridge (transverse hr odd (h:=h+2) (by omega)).reverse (k,r+2)
    (by simp only [k,Leg,col];split <;> omega)
    (by simp only [k,Leg,col];split <;> omega)
    (by rintro ⟨i,j⟩;simp only [cup,trans,dots,box,fed,shaft,Prod.mk.injEq];omega)
    (by rintro ⟨i,j⟩;simp only [cup,spot,fibres,mesh,box,feeds,railKnots,Prod.mk.injEq];omega)
    (by simp only [k,cup,spot,fibres,mesh,box,feeds,railKnots,Prod.mk.injEq];omega)
    (by simp only [fibres,mesh,box];omega)
  refine G.change ?_ ?_ rfl rfl
  · rintro ⟨i,j⟩;simp only [cup,trans,dots,same,box,fed,shaft,Prod.mk.injEq,slab];omega
  rintro ⟨i,j⟩;simp only [k,cup,spot,fibres,mesh,box,feeds,railKnots,Prod.mk.injEq,slabKeys];omega

end Thin.Cord.Two
