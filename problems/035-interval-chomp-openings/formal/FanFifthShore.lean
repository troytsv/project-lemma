import ZeroPassLift
import CrestPassDawnFall
import FanFifthPortLoss
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

open FifthHigh
structure Shore (a c k m i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  par : i=2 ∧ 4≤j ∧ j≤m-2 ∧ j%2=0 ∨ i=3 ∧ j=k+(m-2)
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ z≠k+m)
  tip : P (4*a+1)
  cap : ∀ z,P z → 4*a+1<z → 4*a+k+5≤z ∧ z<4*a+k+m ∧
    (i=2 → 4*a+k+j<z) ∧ (i=3 → z≤4*a+k+(m-3))
  ev : ys a k P%2=1

theorem Shore.one (s : Bounds a c k m) (g : Shore a c k m i j P)
    (u : 4*a+1<y) (p : P y) : Answer a c P (3*a+1) y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b:=g.par
  obtain ⟨l,w,_,_⟩:=g.cap _ p u
  let R:=Interval.duo a c P (3*a+1) y
  refine ⟨(g.q 1 (by omega)).mpr (by omega),⟨p,by unfold D;omega⟩,Port.loss s (P:=R) (i:=i) (j:=j) ?_⟩
  refine ⟨kept s.toSize g.f (by omega) (by omega),b,?_,?_,?_⟩
  · intro z v;unfold R Interval.duo cut;rw [g.q _ v]
    have w₁ : ¬D a c (3*a+1) (3*a+z) ↔ z≠1 := by unfold D;omega
    rw [w₁,and_iff_left (by unfold D;omega : ¬D a c y (3*a+z))]
    exact ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩
  · intro z q h;exact g.cap _ q.1.1 (by have :=q.1.2;unfold D at this;omega)
  have d:=popDrop (P:=P) (Q:=R) (by omega : 4*a+k+1≤y) (by omega : y<5*a) p (by
    intro z h e
    unfold R Interval.duo cut
    rw [and_iff_left_of_imp (show P z → ¬D a c (3*a+1) z from fun v=>by have :=g.cap _ v (by omega);unfold D;omega),
      show ¬D a c y z ↔ z≠y by unfold D;omega])
  have :=g.ev;unfold ys at this ⊢;omega

theorem Shore.holes (s : Bounds a c k m) (g : Shore a c k m i j P)
    (l : 2≤x) (u : x<a) (p : P (3*a+x)) :
    hs a (cut a c P (3*a+x))=4 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  have r : hs a P=3 := threePop (by omega : 1≤i) (by omega) (by omega : 1≤j) (by omega)
    (by omega) (by omega : 1≤k+m) (by omega) (by omega) (by omega)
    (by intro z l u;unfold CrestPass.hole;rw [g.q _ (by omega)];omega)
  have d:=popDrop (P:=CrestPass.hole a (cut a c P (3*a+x))) (Q:=CrestPass.hole a P)
    (by omega : 1≤x) (by omega : x<a+1) (fun t=>t.2 (.inl rfl)) (by
      intro z h e;unfold CrestPass.hole cut
      rw [show ¬D a c (3*a+x) (3*a+z) ↔ z≠x by unfold D;omega]
      by_cases t:z=x
      · subst z;simp [p]
      simp [t])
  unfold hs at r ⊢;omega

theorem Shore.odd (s : Bounds a c k m) (g : Shore a c k m i j P)
    (l : 2≤x) (u : x<a) (p : P (3*a+x)) (h : ys a k (cut a c P (3*a+x))%2=1) :
    Answer a c P (3*a+x) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  let T:=cut a c P (3*a+x)
  let R:=cut a c T (4*a)
  have top : T (4*a):=⟨by rw [show 4*a=3*a+a by omega,g.q _ (by omega)];omega,by unfold D;omega⟩
  have rail : Rail a c k R := by
    refine ⟨kept s.toSize g.f (by omega) (by omega),
      ⟨⟨(g.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨(g.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨g.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z q v;by_cases b:z=4*a+1
    · exact .inl b
    have :=g.cap _ q.1.1 (by have :=q.2;unfold D at this;omega)
    right;omega
  have d : hs a R%2=1 := by
    have e:=popDrop (P:=CrestPass.hole a R) (Q:=CrestPass.hole a T) (by omega : 1≤a)
      (by omega : a<a+1) (fun q=>q.2 (by unfold D;omega)) (by
        intro z h u;unfold CrestPass.hole R cut
        by_cases d:z=a
        · subst z;rw [show 3*a+a=4*a by omega];simp [top,D]
        rw [and_iff_left (by unfold D;omega : ¬D a c (4*a) (3*a+z)),and_iff_left d])
    have h : hs a T=4:=g.holes s l u p
    unfold hs at h ⊢;omega
  have w : ys a k R%2=1 := by
    unfold ys;rw [popEq (Q:=T) (by intro z l b;unfold R cut;rw [and_iff_left (by unfold D;omega : ¬D a c (4*a) z)])]
    exact h
  have night : Night a k m R := fun z=>by have :=(g.q _ (by omega)).mp z.1.1;omega
  have hole : ¬R (3*a+i) := fun z=>by have :=(g.q _ (by omega)).mp z.1.1;omega
  refine ⟨p,top,?_⟩
  rcases par with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact FifthHigh.Odd.loss s (evenTop s) (closeBoth s).1 ⟨rail,hole,d,w⟩ night
  exact Dawn.fall s (evenTop s) (closeBoth s).1 (closeBoth s).2 rail d w hole night
#print axioms Shore.odd
#print axioms Shore.one

end
end Screen.DuoPass.FanFifth
