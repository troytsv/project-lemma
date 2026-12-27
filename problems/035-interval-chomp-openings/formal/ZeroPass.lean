import ZeroPassDeskRight
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem deskZero (s : Bounds a c k m) (h : Desk a c 0 P)
    (fold : Fold a k m P) (xev : XEven a m P) (l : 1≤i) (u : i<a) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases q : i=1
  · subst i
    exact ((clearCenter s h (i:=m) (by omega) (by omega)).flip (by unfold D;omega)).reject
  by_cases d : m≤i
  · by_cases b : i≤k+2
    · exact (clearCenter s h d b).reject
    exact byLeft s h (by omega) u (.inr (by omega)) (by rw [Nat.min_eq_right (by omega)];exact xev)
  by_cases w : pop P (4*a+3) (4*a+i)%2=0
  · exact byLeft s h (by omega) u (.inl (by omega)) (by rw [Nat.min_eq_left (by omega)];exact w)
  by_cases z : pop P (4*a+k+i+1) (5*a)%2=0
  · exact byRight s h (by omega) (by omega) z
  obtain ⟨x,l₁,v,p,b⟩:=popMin (P:=P) (l:=4*a+3) (r:=4*a+i) (by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  have o (t) (g : 3≤t) (r : t<j) : ¬P (4*a+t):=b _ (by omega) (by omega)
  have e : j%2≠1 := fun y=> (fold i (by omega) (by omega) j (by omega) (by omega) p o y).elim w z
  exact byBoth s h (by omega) (by omega) (by omega) (by omega) p o (by omega)

theorem zero (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1) :
    GuardZero a c k m := by
  intro P b h t xev x u v
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  exact deskZero ⟨s,e,l,w⟩ h (t.fold s e) xev (by omega) (by omega)

#print axioms zero

end
end Screen.DuoPass.FifthHigh
