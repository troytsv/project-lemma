module

public import Proof.Rail
public import Proof.Wings

@[expose] public section

namespace Thin.Cord.One
open Fold

variable {r i j k l : Int}

/-- Unconsumed levels on the two rails start at i, j. The unwoven pairs
    start at k. At a join the previous translated key does not belong to
    the next piece, even when the main key in its layer does. -/
def levels (r i j k : Int) (p : Dot) :=
  shaft 0 i r p ∨ shaft r j r p ∨ dots 0 k r (r+1) (2*r) p

def labels (r i j k : Int) (q : Dot) :=
  railKnots 0 i r q ∨ railKnots (r+1) j r q ∨ mesh r k r (r+1) (2*r) q ∨
    ((q.2=2*r+1 ∨ q.2= -r) ∧ k-1≤q.1 ∧ q.1<r)

def fromLeft (r l k : Int) :=
  Chain r 0 (levels r l (k-1) k) (labels r l (k-1) k) (l,0) (r,0)
def fromRight (r l k : Int) :=
  Chain r 0 (levels r (k-1) l k) (labels r (k-1) l k) (l,r) (r,0)

abbrev row (r k : Int) := dots 0 k (k+1) (r+1) (2*r)
abbrev threads (r k : Int) := mesh r k (k+1) (r+1) (2*r)

theorem across (hr : 3≤r) (odd : r%2=1) (hk : k%2=0) :
    Chain r 0 (row r k) (threads r k) (k,r+1) (k,2*r) := by
  apply ribbon _ (fun _ e => e)
  apply flatDots <;> simp only [dots,box,same] <;> omega

theorem last (hr : 3≤r) (odd : r%2=1) (hk : k%2=0)
    (endAt : k+1=r) (_lo : 0≤l) (hi : l≤k) : fromRight r l k := by
  have d := rail r 0 r (r+1) l r (.inr rfl) (by omega)
  have e := d.bridge (across hr odd hk) (k,-r)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p; simp only [shaft,row,dots,box];omega)
    (by intro p; simp only [railKnots,threads,mesh,box];omega)
    (by simp only [railKnots];omega) (by simp only [threads,mesh,box];omega)
  have g := rail r 0 0 0 (k-1) r (.inl rfl) (by omega)
  have f := e.bridge g (k-1,2*r+1)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p;simp only [cup,shaft,row,dots,box];omega)
    (by rintro ⟨u,v⟩;simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box];omega)
    (by simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box];omega)
    (by simp only [railKnots];omega)
  refine f.change ?_ ?_ rfl rfl
  · intro p;simp only [cup,shaft,row,levels,dots,box,same];omega
  rintro ⟨u,v⟩; simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box,labels];omega

theorem nextLeft (hr : 3≤r) (odd : r%2=1) (hk : k%2=0)
    (rise : k+2≤r) (hi : l≤k)
    (rest : fromRight r (k-1) (k+2)) : fromLeft r l k := by
  unfold fromRight at rest
  have d := rail r 0 0 0 l k (.inl rfl) hi
  have e := d.bridge (across hr odd hk).reverse (k,0)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p; simp only [shaft,row,dots,box];omega)
    (by intro p; simp only [railKnots,threads,mesh,box];omega)
    (by simp only [railKnots];omega) (by simp only [threads,mesh,box];omega)
  have f := e.bridge rest (k-1,-r)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p;simp only [cup,shaft,row,dots,box,levels];omega)
    (by rintro ⟨u,v⟩;simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box,labels];omega)
    (by simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box];omega)
    (by simp only [labels,railKnots,mesh,box];omega)
  refine f.change ?_ ?_ rfl rfl
  · intro p;simp only [cup,shaft,row,levels,dots,box,same];omega
  rintro ⟨u,v⟩; simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box,labels];omega

theorem nextRight (hr : 3≤r) (odd : r%2=1) (hk : k%2=0)
    (rise : k+2≤r) (hi : l≤k)
    (rest : fromLeft r (k-1) (k+2)) : fromRight r l k := by
  unfold fromLeft at rest
  have d := rail r 0 r (r+1) l k (.inr rfl) hi
  have e := d.bridge (across hr odd hk) (k,r+1)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p; simp only [shaft,row,dots,box];omega)
    (by intro p; simp only [railKnots,threads,mesh,box];omega)
    (by simp only [railKnots];omega) (by simp only [threads,mesh,box];omega)
  have f := e.bridge rest (k-1,2*r+1)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p;simp only [cup,shaft,row,dots,box,levels];omega)
    (by rintro ⟨u,v⟩;simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box,labels];omega)
    (by simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box];omega)
    (by simp only [labels,railKnots,mesh,box];omega)
  refine f.change ?_ ?_ rfl rfl
  · intro p;simp only [cup,shaft,row,levels,dots,box,same];omega
  rintro ⟨u,v⟩; simp only [cup,railKnots,spot,Prod.mk.injEq,threads,mesh,box,labels];omega

/-- Along the lower part of the rectangle the two rails exchange roles
    with every successive pair of levels. -/
theorem weave {r k l : Int} (hr : 3≤r) (odd : r%2=1) (hk : k%2=0)
    (base : 2≤k) (stop : k<r) (lo : 0≤l) (hi : l≤k) :
    ((r-k)%4=1 → fromRight r l k) ∧ ((r-k)%4=3 → fromLeft r l k) := by
  by_cases done : k+1=r
  · exact ⟨fun _ => last hr odd hk done lo hi,fun _ => by omega⟩
  have D := weave (r:=r) (l:=k-1) (k:=k+2) hr odd (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact ⟨fun _ => nextRight hr odd hk (by omega) hi (D.2 (by omega)),
    fun _ => nextLeft hr odd hk (by omega) hi (D.1 (by omega))⟩
termination_by (r-k).toNat
decreasing_by omega

theorem oddWeft (hr : 3≤r) (odd : r%2=1) :
    (r%4=1 → Weft r 0 r (2*r)) ∧ (r%4=3 → Weft r r 0 (r+1)) := by
  have bottom := weave (r:=r) (l:=0) (k:=2) hr odd (by decide) (by decide)
    (by omega) (by decide) (by decide)
  have top := across hr odd (k:=0) (by decide)
  constructor
  · intro h
    have T := (Strand.mark (0,r)).bridge top (0,r+1)
      (by simp only [Leg,col]; split <;> omega) (by simp only [Leg,col];split <;> omega)
      (by rintro ⟨x,y⟩;simp only [row,dots,box,spot,Prod.mk.injEq];omega)
      (fun _ e => False.elim e) (fun e => e) (by simp only [threads,mesh,box];omega)
    refine ⟨_,_,_,_,bottom.2 (by omega),T,?_,?_,?_,?_⟩
    · rintro ⟨x,y⟩;simp only [levels,shaft,dots,box,cup,spot,Prod.mk.injEq,row];omega
    · rintro ⟨x,y⟩;simp only [labels,railKnots,mesh,box,cup,noneAt,spot,Prod.mk.injEq,threads,false_or];omega
    · rintro ⟨x,y⟩;simp only [cup,levels,shaft,dots,box,same,spot,Prod.mk.injEq,row,flank];omega
    rintro ⟨x,y⟩;simp only [cup,labels,railKnots,mesh,box,noneAt,spot,Prod.mk.injEq,threads,outer,false_or];omega
  intro h
  have T := (Strand.mark (0,0)).bridge top.reverse (0,0)
    (by simp [Leg,col]) (by simp only [Leg,col];split <;> omega)
    (by rintro ⟨x,y⟩;simp only [row,dots,box,spot,Prod.mk.injEq];omega)
    (fun _ e => False.elim e) (fun e => e) (by simp only [threads,mesh,box];omega)
  refine ⟨_,_,_,_,bottom.1 (by omega),T,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩;simp only [levels,shaft,dots,box,cup,spot,Prod.mk.injEq,row];omega
  · rintro ⟨x,y⟩;simp only [labels,railKnots,mesh,box,cup,noneAt,spot,Prod.mk.injEq,threads,false_or];omega
  · rintro ⟨x,y⟩;simp only [cup,levels,shaft,dots,box,same,spot,Prod.mk.injEq,row,flank];omega
  rintro ⟨x,y⟩;simp only [cup,labels,railKnots,mesh,box,noneAt,spot,Prod.mk.injEq,threads,outer,false_or];omega

end Thin.Cord.One
