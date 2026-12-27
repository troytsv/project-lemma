import GapPassHomeTrace
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur
open Bend Dawn

theorem downEven (s : Bounds a c k m) (f : Room a c (3*a) P)
    (zero : P (3*a)) (one : ¬P (3*a+1))
    (p : Prefix a i P) (bound:i≤m-2) (even : cost P a (m-2)%2=0)
    (last : P (3*a+(k+m))) (cap : ∀ x, P x → 4*a≤x → 4*a+k<x) :
    goodAt a c off P (2*a+(m-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  obtain ⟨r,rk⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,b⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  let R:=cut a c P (2*a+(m-1))
  refine ⟨f.haveAt _ (by omega) (by omega),?_⟩
  refine (lowerBoard s.toSize (CrestWord.certify rk b)
    (f.toReady.keep s.toSize (by omega)) ?_).mp (calculate.mpr ?_)
  · intro x p;apply Nat.le_of_not_gt;intro l
    have :=cap _ p.1 (by omega);exact p.2 (by unfold D;omega)
  have d (x) (u : x<a) : R (2*a+x) ↔ x≠m-1 := by
    unfold R cut;rw [and_iff_right (f.haveAt _ (by omega) (by omega))];unfold D;omega
  have q (x) (u : x<a) : R (3*a+x) ↔ P (3*a+x) ∧ (x≤m-2 ∨ x=k+m) := by
    unfold R cut;apply and_congr_right;intro _;unfold D;omega
  have t : Profile.tip a R=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,⟨zero,by unfold D;omega⟩,
      fun p=>by have :=cap _ p.1 (by omega);omega⟩
  have u (x) (l : m<x) (v : x≤m+(1+2*r)) : Profile.slot a R x=lit := by
    rw [slotLit,d _ (by omega),q _ (by omega)];omega
  have line (x) (l : 1≤x) (v : x≤m) : joint a k R x =
      ⟨decide (x≤m-2) && ink P (3*a+x),decide (x≠m-1),decide (x=m),true⟩ := by
    simp only [joint,Joint.mk.injEq,Nat.add_assoc]
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,?_⟩
    · rw [onB,Bool.and_eq_true,decide_eq_true_eq,onB,q _ (by omega)];exact ⟨fun h=>⟨by have :=h.2;omega,h.1⟩,fun h=>⟨h.2,.inl h.1⟩⟩
    · rw [onB,decide_eq_true_eq,d _ (by omega)]
    · rw [onB,decide_eq_true_eq,q _ (by omega)]
      exact ⟨by omega,by intro e;subst x;exact ⟨last,by omega⟩⟩
    rw [onB,d _ (by omega)];omega
  have base (x) (l : 1≤x) (v : x≤m-2) :
      joint a k R x=⟨ink P (3*a+x),true,false,true⟩ := by
    rw [line _ l (by omega),decide_eq_true v,decide_eq_true (by omega : x≠m-1),
      decide_eq_false (by omega : x≠m)];rfl
  have top : joint a k R m=behindH := by
    rw [line _ (by omega) (by omega),decide_eq_false (by omega : ¬m≤m-2),
      decide_eq_true (by omega : m≠m-1),decide_eq_true (rfl : m=m)];rfl
  have side : joint a k R (3+2*n+2)=dropD := by
    rw [line _ (by omega) (by omega),decide_eq_false (by omega : ¬3+2*n+2≤m-2),
      decide_eq_false (by omega : ¬3+2*n+2≠m-1),decide_eq_false (by omega : 3+2*n+2≠m)];rfl
  rw [t,downOut r u,header,b,top,side,show joint a k R (3+2*n+1)=atJ P a (3+2*n+1)
    from base _ (by omega) (by omega)]
  refine insideLow n p ?_ (fun j l u=>base _ (by omega) (by omega)) ?_ ?_
  · rw [base _ (by omega) (by omega),offB.mpr one];rfl
  · intro low
    have tip:P (3*a+(3+2*n+1)):=by rw [show 3+2*n+1=i by omega];exact p.tip
    rw [atJ,onB.mpr tip];decide +kernel
  intro high
  exact Bend.start (3+2*n) (by omega) (by rwa [show 3+2*n+1=m-2 by omega])

#print axioms downEven
end Shade
end
end Screen.DuoPass.Film
