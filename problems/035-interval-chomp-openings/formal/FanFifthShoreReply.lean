import FanFifthShore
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
theorem Shore.even (s : Bounds a c k m) (g : Shore a c k m i j P)
    (l : 2≤x) (u : x<a) (p : P (3*a+x)) (h : ys a k (cut a c P (3*a+x))%2=0) :
    Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  let T:=cut a c P (3*a+x)
  let R:=cut a c T (4*a+1)
  have f : Room a c (3*a) R:=kept s.toSize g.f (by omega) (by omega)
  have cap (z) (q:R z) (v:4*a<z) : 4*a+k<z ∧ z<5*a := by
    have :=g.cap _ q.1.1 (by have :=q.2;unfold D at this;omega)
    omega
  have t (z) (l:z<a) (w:z≠x) (e:z≠i) (d:z≠j) (k₁:z≠k+m) : R (3*a+z) :=
    ⟨⟨(g.q _ (by omega)).mpr ⟨e,d,k₁⟩,by unfold D;omega⟩,by unfold D;omega⟩
  have q0 : R (3*a):=t 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have q1:=t 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have ev : hs a R%2=0 := by
    unfold hs;rw [popEq (Q:=CrestPass.hole a T) (by
      intro z b d;unfold CrestPass.hole R cut
      rw [and_iff_left (by unfold D;omega : ¬D a c (4*a+1) (3*a+z))])]
    exact congrArg (fun n=>n%2) (g.holes s l u p)
  have ys' : ys a k R%2=0 := by
    unfold ys;rw [popEq (Q:=T) (by intro z l b;unfold R cut;rw [and_iff_left (by unfold D;omega : ¬D a c (4*a+1) z)])]
    exact h
  refine ⟨p,⟨g.tip,by unfold D;omega⟩,?_⟩
  by_cases d:m<x ∧ x≤k
  · have v : ∃ z,m<z ∧ z≤k ∧ R (3*a+z) := by
      by_cases e:x=k
      · exact ⟨k-1,by omega,by omega,t _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      exact ⟨k,by omega,by omega,t _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    refine Narrow.bareAny s f q0 ?_ (.inl q1) ev v
    intro z q;apply Nat.le_of_not_gt;intro h
    have :=cap _ q h
    exact q.1.2 (by unfold D;omega)
  exact liftCore s ⟨f,q0,(fun z b u=>t _ (by omega) (by omega) (by omega) (by omega) (by omega)),
    cap,ev,ys'⟩ q1 ⟨i,by omega,by omega,fun q=>((g.q _ (by omega)).mp q.1.1).1 rfl⟩

theorem Shore.loss (s : Bounds a c k m) (g : Shore a c k m i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have par:=g.par
  have q0 : P (3*a):=(g.q 0 (by omega)).mpr (by omega)
  have q1:=(g.q 1 (by omega)).mpr (by omega)
  have mid:=(g.q (k-1) (by omega)).mpr (by omega)
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  by_cases l:x≤3*a
  · exact Narrow.allLow s g.f q0 q1 mid x l ⟨p,r⟩
  by_cases high:4*a+1<x
  · exact ((g.one s high p).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases one:x=3*a+1
  · subst x
    have w:=g.ev;unfold ys at w
    obtain ⟨y,b,u,q,_⟩:=popMin (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (g.one s (by omega) q).reject ⟨p,r⟩
  by_cases top:x=4*a+1
  · subst x
    have e : ys a k (cut a c P (3*a+m))=0 := by
      apply pop0;intro z l u q
      exact q.2 (by unfold D;omega)
    exact ((g.even s (by omega : 2≤m) (by omega) ((g.q _ (by omega)).mpr (by omega))
      (by rw [e])).flip (by unfold D;omega)).reject ⟨p,r⟩
  by_cases base:x=4*a
  · subst x
    let z:=if i=2 then 3 else 2
    have r' : 2≤z ∧ z≤3 ∧ z≠i := by unfold z;split <;>omega
    have w : ys a k (cut a c P (3*a+z))=ys a k P := by
      apply popEq
      intro t l u;unfold cut
      apply and_iff_left_of_imp
      intro t';have :=g.cap _ t' (by omega);unfold D;omega
    exact ((g.odd s r'.1 (by omega) ((g.q _ (by omega)).mpr (by omega))
      (by rw [w];exact g.ev)).flip (by unfold D;omega)).reject ⟨p,r⟩
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases h:ys a k (cut a c P (3*a+z))%2=0
  · exact (g.even s (by omega) (by omega) p h).reject ⟨p,r⟩
  exact (g.odd s (by omega) (by omega) p (by omega)).reject ⟨p,r⟩
#print axioms Shore.loss
end
end Screen.DuoPass.FanFifth
