import CrestPassDawnBright
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem downOut (r : Nat)
    (f : ∀ j, m<j → j≤m+(1+2*r) → Profile.slot a P j=lit) :
    outside m (Profile.slot a P) r 3=6 := by
  induction r with
  | zero => rw [outside,f _ (by omega) (by omega)];decide +kernel
  | succ r ih =>
    rw [outside,f _ (by omega) (by omega),f _ (by omega) (by omega),
      show shrink lit lit 3=3 by decide +kernel]
    exact ih (fun j l u=>f _ l (by omega))

theorem downIn (n : Nat)
    (f : ∀ j, 4≤j → j≤3+2*n → joint a k P j=Profile.first)
    (one : joint a k P 1=Profile.pair)
    (two : (joint a k P 2=Profile.first ∧ joint a k P 3=Profile.first) ∨
      (joint a k P 2=Profile.pair ∧ joint a k P 3=Profile.pair)) :
    CrestRead.inside (joint a k P) right n 182 = 1 := by
  induction n with
  | zero =>
    rw [CrestRead.inside,one]
    rcases two with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega),
      show stride Profile.first Profile.first 182=182 by decide +kernel]
    exact ih (fun j l u=>f _ l (by omega))

theorem down (s : Bounds a c k m) (f : Room a c (3*a) P)
    (zero : P (3*a)) (one : ¬P (3*a+1))
    (two : P (3*a+2) ↔ P (3*a+3)) (high : ∀ i, 4≤i → i≤m-2 → P (3*a+i))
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
  have p (x) (l : 4≤x) (v : x≤m-2) : joint a k R x=Profile.first := by
    rw [base _ (by omega) v,onB.mpr (high _ l v)];rfl
  have top : joint a k R m=behindH := by
    rw [line _ (by omega) (by omega),decide_eq_false (by omega : ¬m≤m-2),
      decide_eq_true (by omega : m≠m-1),decide_eq_true (rfl : m=m)];rfl
  have side : joint a k R (3+2*n+2)=dropD := by
    rw [line _ (by omega) (by omega),decide_eq_false (by omega : ¬3+2*n+2≤m-2),
      decide_eq_false (by omega : ¬3+2*n+2≠m-1),decide_eq_false (by omega : 3+2*n+2≠m)];rfl
  rw [t,downOut r u,header,b,top,side,p _ (by omega) (by omega),
    show openAt behindH dropD Profile.first 6=182 by decide +kernel]
  refine downIn n (fun j l u=>p _ l (by omega)) ?_ ?_
  · rw [base _ (by omega) (by omega),offB.mpr one];rfl
  rw [base _ (by omega) (by omega),base _ (by omega) (by omega)]
  by_cases b : P (3*a+2)
  · rw [onB.mpr b,onB.mpr (two.mp b)];exact .inl ⟨rfl,rfl⟩
  rw [offB.mpr b,offB.mpr (mt two.mpr b)];exact .inr ⟨rfl,rfl⟩

#print axioms down
end Dawn

end
end Screen.DuoPass.FifthHigh
