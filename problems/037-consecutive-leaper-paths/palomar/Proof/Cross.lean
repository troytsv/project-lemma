module

public import Proof.Hinges

@[expose] public section

namespace Thin.Cord.Two
open Fold

variable {r l h k i j : Int} {M E N K : Zone} {x y : Place}

/-- Insert a path from the high rail representative to the low one, in
    place of the step from the high mark of pair 1 to the auxiliary. -/
theorem thread (D : Strand r 0 M E x y (side l h)) (B : Chain r 0 N K (j,0) (i,0))
    (k : Int) (u : l≤k) (v : k<h) (e : k≤i ∧ i≤k+1 ∧ i%2=0)
    (o : k≤j ∧ j≤k+1 ∧ j%2=1)
    (m : Split M N) (z : Split E K)
    (n : ¬ E (k,2*r+2)) (w : ¬ K (k,2*r+2)) :
    Strand r 0 (cup M N) (cup E (cup K (spot (k,2*r+2)))) x y (side (k+1) h) := by
  have t := B.beginKey (q:=(k,2*r+2)) (by simp only [Leg,col];split <;> omega) w
  apply D.graft t (p:=(i,1)) (q:=(k,1)) ⟨rfl,rfl,u,v,e⟩ _ m
  · rintro p f (g|g)
    · exact z _ f g
    exact n ((show p=(k,2*r+2) from g) ▸ f)
  · change Leg _ _ _ _
    simp only [Leg,col];split <;> omega
  · change Leg _ _ _ _
    simp only [Leg,col];split <;> omega
  intro p q b
  unfold side at b ⊢
  exact ⟨by omega,.inr (by intro a; rw [a] at b; simp only at b;omega)⟩

def outerTop (r : Int) (q : Dot) :=
  wall r q ∨ (q.1=0 ∧ (q.2=0 ∨ q.2=2*r+2))

def topLeft (r : Int) (p : Dot) := base r p ∨ shaft 0 0 1 p

theorem first (hr : 3≤r) :
    Strand r 0 (topLeft r) (outerTop r) (start r) (finish r) (side (0+1) r) := by
  have D := (full hr).trim (G:=side 0 r) (fun _ _ f => .inl f)
  have S := thread D (rail r 0 0 0 0 1 (.inl rfl) (by decide)).reverse
    0 (by decide) (by omega) (by decide) (by decide)
    (by intro p;simp only [base,box,shaft];omega)
    (by intro p;simp only [wall,box,railKnots];omega)
    (by simp only [wall,box];omega) (by simp only [railKnots];omega)
  refine S.change (fun _ => Iff.rfl) ?_ rfl rfl
  rintro ⟨x,y⟩;simp only [cup,wall,railKnots,box,spot,Prod.mk.injEq,outerTop];omega

def hooksTop (r : Int) (p : Dot) :=
  topLeft r p ∨ shaft (r+1) 0 1 p ∨ p=(0,r+2)
def ears (r : Int) (q : Dot) :=
  outerTop r q ∨ (q.1=0 ∧ (q.2= -r ∨ q.2=r+2 ∨ q.2=1-r))

theorem bothTop (hr : 4≤r) (even : r%2=0) :
    Strand r 0 (hooksTop r) (ears r) (start r) (finish r) (side 1 r) := by
  have seg := (Strand.mark (r:=r) (a:=0) (1,r+1)).bridge (Strand.mark (0,r+2)) (0,1-r)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by rintro ⟨x,y⟩;simp only [spot,Prod.mk.injEq];omega)
    (fun _ e => False.elim e) (fun e => e) (fun e => e)
  have arc := seg.bridge (Strand.mark (0,r+1)) (0,r+2)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col]; split <;> omega)
    (by rintro ⟨x,y⟩;simp only [cup,spot,Prod.mk.injEq];omega)
    (fun _ _ e => False.elim e)
    (by simp only [cup,spot,Prod.mk.injEq,noneAt,false_or,or_false];omega) (fun e => e)
  have t := arc.beginKey (q:=(0,-r)) (by simp only [Leg,col]; split <;> omega)
    (by simp only [cup,spot,Prod.mk.injEq,noneAt,false_or,or_false];omega)
  have D := (full (by omega : 3≤r)).graft (G:=side 0 r) t (p:=(0,r)) (q:=(0,r+1))
    (.inr ⟨rfl,rfl⟩) (by
      intro p q f; exact ⟨.inl f,.inr (by intro b; rw [b] at f; simp only [side] at f;omega)⟩)
    (by rintro ⟨x,y⟩;simp only [base,box,cup,spot,Prod.mk.injEq];omega)
    (by rintro ⟨x,y⟩;simp only [wall,box,cup,spot,Prod.mk.injEq,noneAt,false_or,or_false];omega)
    (by simp only [Step,Leg,col];split <;> omega)
    (by simp only [Step,Leg,col];split <;> omega)
  have W : Strand r 0 (fun p => base r p ∨ shaft (r+1) 0 1 p ∨ p=(0,r+2))
      (fun q => wall r q ∨ (q.1=0 ∧ (q.2= -r ∨ q.2=r+2 ∨ q.2=1-r)))
      (start r) (finish r) (side 0 r) := by
    refine D.change ?_ ?_ rfl rfl
    · rintro ⟨x,y⟩;simp only [cup,shaft,spot,Prod.mk.injEq,base,box];omega
    rintro ⟨x,y⟩;simp only [cup,wall,box,spot,Prod.mk.injEq,noneAt,false_or,or_false];omega
  have C := thread W (rail r 0 0 0 0 1 (.inl rfl) (by decide)).reverse
    0 (by decide) (by omega) (by decide) (by decide)
    (by rintro ⟨x,y⟩;simp only [base,box,shaft,Prod.mk.injEq];omega)
    (by intro q;simp only [wall,box,railKnots];omega)
    (by simp only [wall,box];omega) (by simp only [railKnots];omega)
  refine C.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩;simp only [cup,hooksTop,topLeft,base,box,shaft,Prod.mk.injEq];omega
  rintro ⟨x,y⟩;simp only [cup,wall,railKnots,box,spot,Prod.mk.injEq,ears,outerTop];omega

end Thin.Cord.Two
