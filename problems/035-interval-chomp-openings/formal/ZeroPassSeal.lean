import ZeroPassDrop
import CoastPassBare
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem «seal» (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (cap : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (same : P (4*a) ↔ P (3*a+(k+m)))
    (live : ∃ t,1≤t ∧ t<m ∧ P (4*a+(k+t))) :
    ¬goodAt a c off P (3*a-1) := by
  have :=s.offset;have :=s.sum;have :=s.l;have :=s.w
  obtain ⟨t,l,u,b⟩:=live
  have p : P (3*a+t):=ZeroRead.below s f b (by unfold D;omega) (by omega)
  have g:=monoPop (fun z=>P (3*a+z)) (l:=1) (show t+1≤m by omega)
  rw [grow _ l,bit1 (P:=fun z=>P (3*a+z)) p] at g
  obtain ⟨j,d,w,r,ht⟩:=popMin (P:=fun z=>P (3*a+z)) (l:=1) (r:=m) (by omega)
  by_cases e : j%2=1
  · exact AtEnd.low s f q0 q1 (mid (k-1) (by omega) (by omega)) (j:=j)
      ⟨d,e,r,ht⟩ (by omega)
  have j₁ : j≠1 := by rintro rfl;exact q1 r
  have first : Head a j P := ⟨by omega,by omega,r,ht⟩
  by_cases gap : ∃ i,1≤i ∧ i<m ∧ ¬P (3*a+(k+i))
  · obtain ⟨i,x,y,g⟩:=gap
    exact dropEnd s f q0 mid cap h ev same first w l u b g x y
  exact roof s f q0 q1 mid cap h same
    (fun i x y=>Classical.byContradiction fun g=>gap ⟨i,x,y,g⟩) first w l u b

theorem endGuard (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (cap : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (same : P (4*a) ↔ P (3*a+(k+m))) :
    ¬goodAt a c off P (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l
  by_cases r : ∃ t,1≤t ∧ t<m ∧ P (4*a+(k+t))
  · exact «seal» s f q0 q1 mid cap h ev same r
  have u : ∀ x,P x → x≤4*a := by
    intro x p;apply Nat.le_of_not_gt;intro l
    obtain ⟨d,w⟩:=cap x p l
    have k₁ (z) (u : 4*a+k+1≤z) (v : z<5*a) (b : P z) : z=4*a+(k+m) := by
      apply Classical.byContradiction;intro e
      exact r ⟨z-(4*a+k),by omega,by omega,by rwa [show 4*a+(k+(z-(4*a+k)))=z by omega]⟩
    rw [popSingle d w p (fun z g v b=>(k₁ z g v b).trans (k₁ _ d w p).symm)] at ev
    omega
  have t :=Narrow.bare s f q0 u (.inr (by rw [Nat.add_assoc];exact same)) h
    (by rw [pop0 (fun z l u v=>v (mid z (by omega) (by omega)))];omega)
  exact fun g=>(Interval.recursion.mp t).2 ⟨_,g⟩

#print axioms «seal»
#print axioms endGuard

end
end Screen.DuoPass.FifthHigh
