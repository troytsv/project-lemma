import CrestPassShadeOther
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Shade
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


variable {Q : Board}
variable (s : Bounds a c k m) (B : State a c k m h r b Q P)
include s B

theorem State.shift (u : h<r) :
    cut a c P (2*a+k+r) (2*a+k+(r-1)) ∧
    State a c k m h (r-2) b Q (duo a c P (2*a+k+r) (2*a+k+(r-1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.wave.ev
  let T:=duo a c P (2*a+k+r) (2*a+k+(r-1))
  have g (z) (v : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≤r-2 := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  refine ⟨⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    show State a c k m h (r-2) b Q T from ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
      by omega,⟨B.wave.lo,by omega,B.wave.ev,by omega,fun p=>B.wave.miss p.1.1,?_,?_⟩,
      ?_,B.run,B.bw,?_,?_,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (g j (by omega)).mpr ⟨B.wave.full _ l u,by omega⟩
  · intro j l u e;rw [g _ (by omega),g _ (by omega),B.wave.agree j l (by omega) e]
    exact and_congr_right fun _=>by omega
  · intro x l v;unfold T;rw [duo_eq,B.d _ l v];unfold Gone D;omega
  · intro j v;unfold T;rw [duo_eq,B.q _ v];exact and_iff_left (by unfold Gone D;omega)
  · intro j l u p;exact Nat.not_le.mpr l ((g j u).mp p).2
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

theorem State.together (l : h<i) (v : i≤r) (p : P (3*a+k+i)) :
    ∃ y, cut a c P (3*a+k+i) y ∧ State a c k m h r b Q (duo a c P (3*a+k+i) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.wave.ev
  obtain ⟨j,d,y,e,q⟩ : ∃ j, j%2=0 ∧ ∃ y, ((i=j ∧ y=j-1) ∨ (i=j-1 ∧ y=j)) ∧ P (3*a+k+y) := by
    by_cases b : i%2=0
    · exact ⟨i,b,i-1,.inl ⟨rfl,rfl⟩,(B.wave.agree i l v b).mp p⟩
    exact ⟨i+1,by omega,i+1,.inr ⟨by omega,rfl⟩,(B.wave.agree _ (by omega) (by omega) (by omega)).mpr p⟩
  let T:=duo a c P (3*a+k+i) (3*a+k+y)
  have g (z) (v : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≠j ∧ z≠j-1 := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  refine ⟨_,⟨q,by unfold D;omega⟩,show State a c k m h r b Q T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     ?_,B.run,B.bw,?_,fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (g j (by omega)).mpr ⟨B.wave.full _ l u,by omega⟩
  · intro j l u e;rw [g _ (by omega),g _ (by omega),B.wave.agree j l u e]
    exact and_congr_right fun _=>by omega
  · intro x l u;unfold T;rw [duo_eq,B.d _ l u];unfold Gone D;omega
  · intro j v;unfold T;rw [duo_eq,B.q _ v];exact and_iff_left (by unfold Gone D;omega)
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

theorem State.twice (l : 4*a≤x) (p : P x) :
    ∃ y, cut a c P x y ∧ State a c k m h r b Q (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.cap _ p l
  have e:=B.ev;unfold ys at e
  obtain ⟨y,b',u,q,d⟩:=popOther (by omega) (by omega) p e
  let T:=duo a c P x y
  have cz (z) (l : z<4*a) : T z ↔ P z := by
    unfold T;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  refine ⟨_,⟨q,by unfold D;omega⟩,show State a c k m h r b Q T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     fun z l u=>(cz _ (by omega)).trans (B.d _ l u),
     B.run,B.bw,fun j v=>(cz _ (by omega)).trans (B.q _ v),
     fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (cz _ (by omega)).mpr (B.wave.full _ l u)
  · intro j l u e;rw [cz _ (by omega),cz _ (by omega)];exact B.wave.agree _ l u e
  have w:=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p q d.symm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ys T;unfold duo at w ⊢;omega

#print axioms State.shift
#print axioms State.together
#print axioms State.twice


theorem State.twin (l : 2≤t) (u : t<b) (p : P (3*a+t)) :
    ∃ y U, cut a c P (3*a+t) y ∧ State a c k m h r b U (duo a c P (3*a+t) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.ev;have :=B.bw;have :=B.u;have :=B.wave.hi
  have qp:=(B.q _ (by omega)).mp p
  obtain ⟨j,e,y,d,q⟩ : ∃ j, j%2=0 ∧ ∃ y, ((t=j ∧ y=j+1) ∨ (t=j+1 ∧ y=j)) ∧ Q y := by
    by_cases z : t%2=0
    · exact ⟨t,z,t+1,.inl ⟨rfl,rfl⟩,(B.run.tw _ l u z).mp qp⟩
    exact ⟨t-1,by omega,t-1,.inr ⟨by omega,rfl⟩,(B.run.tw _ (by omega) (by omega) (by omega)).mpr
      (by rwa [show t-1+1=t by omega])⟩
  let U : Board := fun z=>Q z ∧ z≠j ∧ z≠j+1
  have ru : Run U b := by
    refine ⟨B.run.lo,B.run.ev,⟨B.run.zero,by omega⟩,fun p=>B.run.one p.1,?_,?_⟩
    · intro z l u e';exact and_congr (B.run.tw _ l u e') (by omega)
    intro z u;unfold U;rw [B.run.hi _ u];omega
  let T:=duo a c P (3*a+t) (3*a+y)
  have eq (x) (g : x<4*a) : T x ↔ P x ∧ x≠3*a+j ∧ x≠3*a+(j+1) := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have ge (z) (l : 1≤z) (u : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) := by
    rw [eq _ (by omega)];exact and_iff_left (by omega)
  refine ⟨_,U,⟨(B.q _ (by omega)).mpr q,by unfold D;omega⟩,show State a c k m h r b U T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     ?_,ru,B.bw,?_,fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro z l u;exact (ge _ l (by omega)).mpr (B.wave.full _ l u)
  · intro z l u e;rw [ge _ (by omega) (by omega), ge _ (by omega) (by omega)];exact B.wave.agree _ l u e
  · intro z l u;rw [eq _ (by omega),B.d _ l u];omega
  · intro z u;rw [eq _ (by omega),B.q _ u];exact and_congr_right fun _=>by omega
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

#print axioms State.twin

end Shade
end
end Screen.DuoPass.FifthHigh

