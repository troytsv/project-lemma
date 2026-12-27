module

public import Proof.RightPair

@[expose] public section
namespace Thin.Cord.Two
open Fold

private def layers (r h l : Int) (p : Dot) :=
  shaft (r+1) h r p ∨ shaft 0 l r p ∨ dots 0 h r (r+2) (2*r) p
private def reserved (r h : Int) (q : Dot) :=
  h≤q.1 ∧ q.1<r ∧ (q.2=r+2 ∨ 1-r≤q.2 ∧ q.2≤ -1 ∨
    h<q.1 ∧ (q.2=0 ∨ q.2=2*r+1))

variable {r h l : Int}

private def rest (r h l : Int) :=
  Chain r 0 (layers r h l) (reserved r h) (h,2*r) (r,r+1)

private theorem stopPair (hr : 3≤r) (odd : r%2=1) (stop : h+1=r) (skip : r<l) :
    rest r h l := by
  have t := (transverse hr odd (h:=h) (by omega)).bridge
    (rail r 0 (r+1) (r+2) h r (.inr (by omega)) (by omega)) (h,1-r)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by intro p;simp only [shaft,trans,dots,box];omega)
    (by intro p;simp only [railKnots,fibres,mesh,box];omega)
    (by simp only [fibres,mesh,box];omega) (by simp only [railKnots];omega)
  refine t.change ?_ ?_ rfl rfl
  · intro p; simp only [cup,layers,shaft,trans,dots,same,box];omega
  rintro ⟨i,j⟩;simp only [cup,railKnots,fibres,mesh,box,spot,Prod.mk.injEq,reserved];omega

private def sector (r h l j : Int) (p : Dot) :=
  shaft 0 l j p ∨ shaft (r+1) h (h+3) p ∨ dots 0 h (h+3) (r+2) (2*r) p
private def inUse (r h j : Int) (q : Dot) :=
  h≤q.1 ∧ q.1≤h+3 ∧ (q.2=r+2 ∨ 1-r≤q.2 ∧ q.2≤ -1 ∨
    h<q.1 ∧ (q.2=0 ∨ q.2=2*r+1)) ∨ (j=h+5 ∧ q=(h+4,0))

/-- Feed each paired block along the next piece of the left rail.
    The key on layer h+1 changes with the starting level of this piece. -/
private theorem stepPair {j : Int} (hr : 3≤r) (odd : r%2=1) (e : h%2=0)
    (reach : h+5≤r) (lo : l=h+1 ∨ l=h+2) (hi : j=h+4 ∨ j=h+5) :
    Chain r 0 (sector r h l j) (inUse r h j) (h,2*r) (j,0) := by
  let b : Int := if l=h+2 then 0 else 2*r+1
  have t := (paired hr odd (h:=h) (by omega) e).bridge
    (rail r 0 0 0 l j (.inl rfl) (by omega)) (h+1,b)
    (by simp only [Leg,col,b];split <;> split <;> omega)
    (by simp only [Leg,col,b];split <;> split <;> omega)
    (by rintro ⟨u,v⟩;simp only [slab,fed,shaft,dots,box,Prod.mk.injEq];omega)
    (by intro p;simp only [slabKeys,railKnots]; omega)
    (by simp only [slabKeys,b];split <;> omega)
    (by simp only [railKnots,b];split <;> omega)
  refine t.change ?_ ?_ rfl rfl
  · rintro ⟨u,v⟩;simp only [cup,slab,fed,shaft,dots,same,box,sector,Prod.mk.injEq];omega
  rintro ⟨u,v⟩;simp only [cup,slabKeys,spot,Prod.mk.injEq,railKnots,inUse,b];split <;> omega

private theorem advance {j : Int} (hr : 3≤r) (odd : r%2=1) (e : h%2=0)
    (reach : h+5≤r) (lo : l=h+1 ∨ l=h+2) (hi : j=h+4 ∨ j=h+5)
    (D : rest r (h+4) (j+1)) : rest r h l := by
  unfold rest at D
  let b : Int := if j=h+4 then 0 else 2*r+1
  have U := stepPair hr odd e reach lo hi
  have t := U.bridge D (h+4,b)
    (by simp only [Leg,col,b];split <;> split <;> omega)
    (by simp only [Leg,col,b];split <;> split <;> omega)
    (by intro p;simp only [sector,shaft,dots,box,layers];omega)
    (by rintro ⟨u,v⟩;simp only [inUse,reserved,Prod.mk.injEq];omega)
    (by simp only [b,inUse,Prod.mk.injEq];split <;> omega)
    (by simp only [b,reserved];split <;> omega)
  refine t.change ?_ ?_ rfl rfl
  · intro p;simp only [cup,layers,sector,shaft,dots,same,box];omega
  rintro ⟨u,v⟩;simp only [cup,reserved,spot,inUse,b,Prod.mk.injEq];split <;> omega

private theorem wind {r h l : Int} (hr : 3≤r) (odd : r%2=1) (e : h%2=0)
    (reach : h+5≤r) (lo : l=h+1 ∨ l=h+2) (progress : (r-h)%4=1) : rest r h l := by
  by_cases b : h+5=r
  · apply advance (j:=h+5) hr odd e reach lo (.inr rfl)
    exact stopPair hr odd (by omega) (by omega)
  apply advance (j:=h+4) hr odd e reach lo (.inl rfl)
  exact wind hr odd (by omega) (by omega) (.inl rfl) (by omega)
termination_by (r-h).toNat
decreasing_by omega

theorem oddOne (hr : 3≤r) (eq : r%4=1) :
    Chain r 0 (Gnd r (r+2) 0) (Key r (r+2)) (0,r) (0,2*r) := by
  have B := wind (h:=0) (l:=2) hr (by omega) (by decide) (by omega) (.inr rfl) (by omega)
  have D := (first hr).clear.glue B.reverse
    (by simp only [Step,Leg,col];split <;> omega)
    (by intro p;simp only [topLeft,base,box,shaft,layers,dots];omega)
    (by intro p;simp only [outerTop,wall,box,reserved];omega)
  refine D.change ?_ ?_ rfl rfl
  · intro p;simp only [cup,topLeft,base,box,shaft,layers,dots,same,Gnd];omega
  intro p;simp only [cup,outerTop,wall,box,reserved,Key];omega

end Thin.Cord.Two
