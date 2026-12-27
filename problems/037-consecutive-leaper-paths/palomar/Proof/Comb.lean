module

public import Proof.Tooth

@[expose] public section
namespace Thin.Cord.Two
open Fold
variable {r h k : Int}

/-- A new pair of left rail marks and the adjacent end of the strip.
    Only the final pair uses the main key one layer sooner. -/
private def trio (r h : Int) (p : Dot) := shaft 0 (h-1) h p ∨ p=(h,2*r)
private def trioKeys (r h : Int) (q : Dot) :=
  h-1≤q.1 ∧ q.1≤h ∧ q.1<r ∧ (q.2=0 ∨ q.2=2*r+1)

private theorem triangle (hr : 6≤h) (he : h%2=0) (le : h≤r) :
    Chain r 0 (trio r h) (trioKeys r h) (h-1,0) (h,0) := by
  have w := (Strand.mark (r:=r) (a:=0) (h-1,0)).bridge (Strand.mark (h,2*r)) (h-1,2*r+1)
    (by simp only [Leg,col];split <;> omega) (by simp only [Leg,col];split <;> omega)
    (by rintro ⟨i,j⟩;simp only [spot,Prod.mk.injEq];omega)
    (fun _ a => False.elim a) (fun a => a) (fun a => a)
  let j := min h (r-1)
  have C := w.bridge (Strand.mark (h,0)) (j,0)
    (by simp only [j,Leg,col];split <;> omega) (by simp only [j,Leg,col];split <;> omega)
    (by rintro ⟨x,y⟩;simp only [cup,spot,Prod.mk.injEq];omega)
    (fun _ _ a => False.elim a)
    (by simp only [cup,spot,noneAt,Prod.mk.injEq,false_or,or_false];omega) (fun a => a)
  refine C.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩;simp only [cup,spot,Prod.mk.injEq,trio,shaft];omega
  rintro ⟨x,y⟩;simp only [cup,spot,Prod.mk.injEq,noneAt,false_or,or_false,trioKeys,j];omega

private theorem another (hr : 6≤h) (he : h%2=0) (le : h≤r) (D : Claw r (h-2)) :
    Claw r h := by
  have C := thread D (triangle hr he le) (h-1) (by omega) (by omega)
    (by omega) (by omega)
    (by
      rintro ⟨i,j⟩
      simp only [comb,hooksTop,topLeft,base,shaft,box,dots,same,trio,Prod.mk.injEq];omega)
    (by intro p;simp only [combKeys,ears,outerTop,wall,box,mesh,trioKeys];omega)
    (by simp only [combKeys,ears,outerTop,wall,box,mesh];omega)
    (by simp only [trioKeys];omega)
  rw [show h-1+1=h by omega] at C
  refine C.change ?_ ?_ rfl rfl
  · rintro ⟨i,j⟩
    change (hooksTop _ _ ∨ _ ∨ _ : Prop) ∨ _ ↔ hooksTop _ _ ∨ _ ∨ _
    simp only [trio,dots,box,same,shaft,Prod.mk.injEq]
    constructor
    · rintro ((e|e)|e)
      · exact .inl e
      · exact .inr (by omega)
      exact .inr (by omega)
    rintro (e|e)
    · exact .inl (.inl e)
    rcases (show (i,j).2=0 ∨ (i,j).2≠0 by omega) with z|z
    · by_cases side : i≤h-2
      · exact .inl (.inr (by omega))
      exact .inr (by omega)
    by_cases t : i=h ∧ j=2*r
    · exact .inr (.inr t)
    exact .inl (.inr (by omega))
  rintro ⟨i,j⟩ ((e|e|e)|e|e)
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (by simp only at e ⊢;omega))
  · exact .inr (.inr (by simp only [trioKeys] at e ⊢;omega))
  exact .inr (.inr (by simp only [spot,Prod.mk.injEq] at e ⊢;omega))

theorem growClaw {r h : Int} (hr : 4≤r) (he : r%2=0) (ht : 4≤h) (hh : h%2=0) (le : h≤r) :
    Claw r h := by
  by_cases eq : h=4
  · subst h; exact beginClaw hr he
  apply another (by omega) hh le
  exact growClaw hr he (by omega) (by omega) (by omega)
termination_by h.toNat
decreasing_by omega

end Thin.Cord.Two
