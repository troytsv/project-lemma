import EdgeFifthEdges
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {g : Nat → Joint}
def switch (t j : Nat) := if t≤j then 1 else 0

theorem dRead (b t : Nat) (l : 1≤t) (u : t≤3+2*b+3)
    (above : ∀ j, t<j → j≤3+2*b+3 → g j=pair ∨ (j≤3+2*b+1 ∧ g j=behindH))
    (mid : g t=dropD)
    (below : ∀ j, 1≤j → j<t → g j=pair ∨ g j=first)
    (bot : 1<t → g 1=pair)
    (two : (t=1 → g 2=behindH) ∧ (2<t → g 2=first)) :
    CrestRead.inside g ⟨true,true,true⟩ b (header b g 6)=0 := by
  have top (j) (v : 3+2*b+2≤j) (h : j≤3+2*b+3) :
      (g j,switch t (j-1)) ∈ highD (switch t j) := by
    unfold switch
    rcases Nat.lt_trichotomy j t with r|rfl|r
    · rcases below _ (by omega) r with x|x <;> rw [x,ite_eq_right (by omega),ite_eq_right (by omega)] <;> decide
    · rw [mid,ite_eq_right (by omega : ¬j≤j-1),ite_eq_left (by omega : j≤j)];decide
    rcases above _ r h with x|x
    · rw [x,ite_eq_left (by omega),ite_eq_left (by omega)];decide
    omega
  refine follow (g:=edgeD) (base:=highD) (e:=endD) (states:=scanD.bank)
    (z:=scanD.tip) (q:=6) startD loopD stopD (f:=g) (switch t) b ?_ ?_ ?_ ?_
  · have h:=top (3+2*b+3) (by omega) (by omega)
    rw [show switch t (3+2*b+3)=1 from ite_eq_left u,show 3+2*b+3-1=3+2*b+2 by omega] at h
    exact h
  · have h:=top (3+2*b+2) (by omega) (by omega)
    rw [show 3+2*b+2-1=3+2*b+1 by omega] at h
    exact h
  · intro j v h
    unfold switch
    rcases Nat.lt_trichotomy j t with r|rfl|r
    · rcases below _ (by omega) r with x|x <;> rw [x,ite_eq_right (by omega),ite_eq_right (by omega)] <;> decide
    · rw [mid,ite_eq_right (by omega : ¬j≤j-1),ite_eq_left (by omega : j≤j)];decide
    rcases above _ r (by omega) with x|⟨_,x⟩ <;>
      rw [x,ite_eq_left (by omega),ite_eq_left (by omega)] <;> decide
  unfold switch
  rcases Nat.lt_trichotomy t 2 with v|rfl|v
  · obtain rfl : t=1 := by omega
    rw [two.1 rfl,mid];decide
  · rw [mid,bot (by omega)];decide
  rw [two.2 v,bot (by omega),ite_eq_right (by omega)];decide

theorem nRead (b t : Nat) (l : 1≤t) (u : t≤3+2*b+1)
    (top : g (3+2*b+3)=first ∧ g (3+2*b+2)=first)
    (above : ∀ j, t<j → j≤3+2*b+1 → g j=first ∨ g j=pair)
    (mid : g t=notch ∨ g t=lastN)
    (below : ∀ j, 1≤j → j<t → g j=solid ∨ g j=behindH)
    (bot : (t=1 → g 1=lastN) ∧ (1<t → g 1=behindH))
    (two : (t=1 → g 2=first) ∧ (t=2 → g 2=notch) ∧ (2<t → g 2=solid)) :
    CrestRead.inside g right b (header b g 7)=0 := by
  refine follow (g:=edgeN) (base:=highN) (e:=endN) (states:=scanN.bank)
    (z:=scanN.tip) (q:=7) startN loopN stopN (f:=g) (switch t) b ?_ ?_ ?_ ?_
  · unfold switch;rw [top.1,ite_eq_left (by omega)];decide
  · unfold switch highN;rw [top.2,ite_eq_left (by omega)];decide
  · intro j v h
    unfold switch
    rcases Nat.lt_trichotomy j t with r|rfl|r
    · rcases below _ (by omega) r with x|x <;> rw [x,ite_eq_right (by omega),ite_eq_right (by omega)] <;> decide
    · rcases mid with x|x <;> rw [x,ite_eq_right (by omega : ¬j≤j-1),ite_eq_left (by omega : j≤j)] <;> decide
    rcases above _ r h with x|x <;>
      rw [x,ite_eq_left (by omega),ite_eq_left (by omega)] <;> decide
  unfold switch
  rcases Nat.lt_trichotomy t 2 with v|rfl|v
  · rw [two.1 (by omega),bot.1 (by omega),ite_eq_left (by omega)];decide
  · rw [two.2.1 rfl,bot.2 (by omega)];decide
  rw [two.2.2 v,bot.2 (by omega),ite_eq_right (by omega)];decide
#print axioms dRead
#print axioms nRead
end
end Screen.DuoPass.EdgeFifth.Solo
