module

public import Proof.Comb
public import Proof.EvenOne

@[expose] public section
namespace Thin.Cord.Two
open Fold

def rightSide (r : Int) (p : Dot) := upper r p ∨ jewels (r+1) (r+2) 2 r p
def rightKeys (r : Int) (q : Dot) := mesh r 0 2 (r+2) (2*r) q ∨ hooks (r+2) (1-r) 1 r q

variable {r : Int}

theorem rightStrip (hr : 4≤r) (he : r%2=0) :
    Chain r 0 (rightSide r) (rightKeys r) (0,2*r) (r,r+1) := by
  have D := adorned r (r+1) (r+2) (r+2) (1-r) 2 r (by omega) (.inr (by omega))
    (by omega) (by omega) (by
      intro k hk
      refine ⟨?_,?_,?_⟩ <;> simp only [Leg,col] <;> split <;> omega)
  have C := (across hr he).bridge D (1,r+2)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by rintro ⟨i,j⟩;simp only [upper,dots,box,Prod.mk.injEq,jewels,shaft];omega)
    (by intro p;simp only [mesh,box,hooks];omega)
    (by simp only [mesh,box];omega) (by simp only [hooks];omega)
  refine C.change (fun _ => Iff.rfl) ?_ rfl rfl
  rintro ⟨x,y⟩;simp only [cup,mesh,box,spot,Prod.mk.injEq,hooks,rightKeys];omega

private def early (r : Int) (p : Dot) : Prop :=
  p.2≤r ∨ (p.2≤r+2 ∧ p.1≤1) ∨ (p.2≥r+3 ∧ p.1≥2)

private theorem combHere (hr : 4≤r) (he : r%2=0) (p : Dot) :
    comb r r p ↔ Gnd r (r+2) 0 p ∧ early r p := by
  rcases p with ⟨x,y⟩
  simp only [comb,hooksTop,topLeft,base,box,shaft,Prod.mk.injEq,dots,same,Gnd,early]
  by_cases z : y=r+2
  · subst y;omega
  by_cases a : y=0 <;> omega

private theorem rightHere (hr : 4≤r) (he : r%2=0) (p : Dot) :
    rightSide r p ↔ Gnd r (r+2) 0 p ∧ ¬ early r p := by
  rcases p with ⟨x,y⟩
  simp only [rightSide,upper,dots,box,same,Prod.mk.injEq,jewels,shaft,Gnd,early]
  by_cases z : y=r+2
  · subst y;omega
  omega

private theorem partition (hr : 4≤r) (he : r%2=0) (p : Dot) :
    (comb r r p ∨ rightSide r p ↔ Gnd r (r+2) 0 p) ∧ ¬(comb r r p ∧ rightSide r p) := by
  rw [combHere hr he,rightHere hr he]
  by_cases e : early r p <;> simp [e]

theorem evenZero (hr : 4≤r) (he : r%2=0) :
    Chain r 0 (Gnd r (r+2) 0) (Key r (r+2)) (0,r) (0,2*r) := by
  have D := (growClaw hr he hr he (Int.le_refl _)).clear
  have C := D.glue (rightStrip hr he).reverse
    (by simp only [Step,Leg,col]; split <;> omega)
    (fun p f g => (partition hr he p).2 ⟨f,g⟩)
    (by intro p;simp only [combKeys,ears,outerTop,wall,box,mesh,rightKeys,hooks];omega)
  refine C.change (fun p => (partition hr he p).1) ?_ rfl rfl
  intro p; simp only [cup,combKeys,ears,outerTop,wall,box,mesh,rightKeys,hooks,Key];omega

end Thin.Cord.Two
