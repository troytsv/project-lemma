module

public import Proof.OddThree
public import Proof.OddOne
public import Proof.EvenFace
public import Proof.PlusOne

@[expose] public section
namespace Thin.Cord
open Fold Two

theorem plus_two {r n : Nat} (hr : 3≤r) (hn : n=3*r+3) :
    ClosedAt r (3*r+1) n (2*(r+1)*n-2) := by
  have h : Room r (r+2) 0 := by constructor <;> omega
  by_cases e : r%2=1
  · have C : Chain r 0 (Gnd r (r+2) 0) (Key r (r+2)) (0,r) (0,2*(r:Int)) := by
      by_cases t : r%4=1
      · exact oddOne (by omega) (by omega)
      exact oddThree (by omega) (by omega)
    have A : Panel r n 0 (r,3*r+1) (r,2*r) :=
      panel_at h (by omega) C
        (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
        (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
    apply panel_close hr (by omega) A (A.reflect false (by simp;omega)) <;>
      simp only [Jump,Direct,Panel.turn,Bool.false_eq_true,↓reduceIte] <;> omega
  have C := evenZero (r:=r) (by omega) (by omega)
  have D := evenOne (r:=r) (by omega) (by omega)
  have A : Panel r n 0 (r,r) (r,2*r) :=
    panel_at h (by omega) C
      (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
      (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
  have h' : Room r (r+2) 1 := by constructor <;> omega
  have B : Panel r n 1 (r,1) (r,r+1) :=
    panel_at h' (by omega) D
      (by simp [paint,name,draw,col])
      (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
  apply panel_close hr (by omega) (A.reflect true (by simp;omega)) B <;>
    simp only [Jump,Direct,Panel.turn,↓reduceIte] <;> omega

end Thin.Cord
