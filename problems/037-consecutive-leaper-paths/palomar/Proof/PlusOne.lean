module

public import Proof.Panel
public import Proof.FaceCount
public import Proof.Weft
public import Proof.Elbow

@[expose] public section
namespace Thin.Cord
open Fold

variable {r n a : Nat} {m : Int} {x y : Dot} {z w : Point}

theorem panel_at (h : Room r m a) (size : 2*(r:Int)+1+m=n)
    (C : Chain r a (Gnd r m a) (Key r m) x y)
    (u : paint r a (.inl x)=z) (v : paint r a (.inl y)=w) : Panel r n a z w := by
  have D := show_panel h C
  rw [size,u,v] at D
  simpa using D

namespace One

theorem plan {r : Int} (hr : 3≤r) :
    (r%4=3 → Chain r 0 (Gnd r (r+1) 0) (Key r (r+1)) (0,1) (0,r+1)) ∧
    (r%4≠3 → Chain r 0 (Gnd r (r+1) 0) (Key r (r+1)) (0,1) (0,2*r)) := by
  constructor
  · intro h
    exact close hr (.inl rfl) (.inr rfl) (crossed hr) ((oddWeft hr (by omega)).2 h)
  intro h
  apply close (b:=0) (d:=r) hr (.inr rfl) (.inl rfl) (straight hr)
  by_cases e : r%2=0
  · exact evenWeft hr e
  exact (oddWeft hr (by omega)).1 (by omega)

end One

theorem plus_one (hr : 3≤r) (hn : n=3*r+2) :
    ClosedAt r (3*r+1) n (2*(r+1)*n-2) := by
  have h : Room r (r+1) 0 := by constructor <;> omega
  have D := One.plan (r:=r) (by omega)
  by_cases e : (r:Int)%4=3
  · have p : Panel r n 0 (r,2*r+2) (r,r+1) :=
      panel_at h (by omega) (D.1 e)
        (by simp [paint,name,draw,col];omega)
        (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
    apply panel_close hr (by omega) p (p.reflect false (by simp;omega)) <;>
      simp only [Jump,Direct,Panel.turn,Bool.false_eq_true,↓reduceIte] <;> omega
  have p : Panel r n 0 (r,2*r+2) (r,2*r) :=
    panel_at h (by omega) (D.2 e)
      (by simp [paint,name,draw,col];omega)
      (by simp only [paint,name,draw,col,Prod.mk.injEq]; split <;> omega)
  apply panel_close hr (by omega) p (p.reflect true (by simp;omega)) <;>
    simp only [Jump,Direct,Panel.turn,↓reduceIte] <;> omega

end Thin.Cord
