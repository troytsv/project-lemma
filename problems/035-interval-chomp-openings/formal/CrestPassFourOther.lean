import CrestPassFourV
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
namespace Quad
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


variable (s : Bounds a c k m) (B : State a c k m h r P)
include s B

theorem State.wallReply (l : 2≤t) (u : t<r) (p : P (2*a+k+t)) :
    Answer a c P (2*a+k+t) (2*a+k) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  let R:=duo a c P (2*a+k+t) (2*a+k)
  have d (j) (u : j<a) : R (2*a+j) ↔ j≤k+r ∧ j≠k ∧ j≠k+t := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ j≠1 ∧ j≠4 ∧ j<k := by
    unfold R;rw [duo_eq,B.q _ u];unfold Gone D;omega
  have g (j) (v : 1≤j) (u : j≤m) : ¬R (3*a+k+j) := fun p=>p.2 (by unfold D;omega)
  refine ⟨p,⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  refine check (P:=R) (w:=.dk) (p:=Lake.blank) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr (by omega))
    (by omega) B.u B.wave.en (darkLine s ?_ ?_) (by decide +kernel) (by decide +kernel)
    ?_ (wall (by omega) B.wave.en l u ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · rw [slotDark,q _ (by omega),d _ (by omega)];omega
  · intro j l u;rw [slotBoth,q _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,g _ (by omega) u,by omega⟩
  intro j l u
  exact glyph (by rw [q _ (by omega)];omega) (by rw [d _ (by omega),iff_true];omega)
    (by rw [iff_false];exact g _ l (by omega)) (by rw [Nat.add_assoc,d _ (by omega)];omega)

theorem State.edgeReply (l : 3≤t) (u : t≤r-2) (p : P (3*a+t)) (z : P (3*a+k+r)) :
    Answer a c P (3*a+t) (2*a+(r-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  let R:=duo a c P (3*a+t) (2*a+(r-1))
  have d (j) (u : j<a) : R (2*a+j) ↔ j≤k+r ∧ j≠r-1 := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ j≠1 ∧ j≠4 ∧ j≠t ∧ j<r-1 := by
    unfold R;rw [duo_eq,B.q _ u];unfold Gone D;omega
  have g (j) (v : 1≤j) (u : j≤m) : R (3*a+k+j) ↔ j=r := by
    unfold R;rw [duo_eq];unfold Gone D
    exact ⟨fun p=>by have : j≤r:=Nat.le_of_not_gt fun d=>B.top _ d u p.1;have :=p.2;omega,
      fun e=>by subst j;exact ⟨z,by omega⟩⟩
  have ne:=(B.q _ (by omega)).mp p
  refine ⟨p,⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  refine check (P:=R) (w:=.d9) (p:=lastN) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr (by omega))
    (by omega) B.u B.wave.en (z:=6) ?_ (by decide +kernel) (by decide +kernel)
    ?_ (diagonal (by omega) B.wave.en ⟨l,ne.2⟩ u ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · intro i e;apply Dawn.downOut;intro j l u;rw [slotLit,q _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,lastN,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),g _ (by omega) u,Nat.add_assoc (2*a) k,d _ (by omega)]
    omega
  intro j l u
  exact glyph (q _ (by omega)) (by rw [d _ (by omega)];omega) (g _ l (by omega))
    (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)

#print axioms State.edgeReply
#print axioms State.wallReply



theorem State.shift (u : h<r) :
    cut a c P (2*a+k+r) (2*a+k+(r-1)) ∧
    State a c k m h (r-2) (duo a c P (2*a+k+r) (2*a+k+(r-1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.wave.ev
  let T:=duo a c P (2*a+k+r) (2*a+k+(r-1))
  have g (z) (v : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≤r-2 := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  refine ⟨⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    show State a c k m h (r-2) T from ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
      by omega,⟨B.wave.lo,by omega,B.wave.ev,by omega,fun p=>B.wave.miss p.1.1,?_,?_⟩,
      ?_,?_,?_,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (g j (by omega)).mpr ⟨B.wave.full _ l u,by omega⟩
  · intro j l u e;rw [g _ (by omega),g _ (by omega),B.wave.agree j l (by omega) e]
    exact and_congr_right fun _=>by omega
  · intro x l v;unfold T;rw [duo_eq,B.d _ l v];unfold Gone D;omega
  · intro j v;unfold T;rw [duo_eq,B.q _ v];unfold Gone D;omega
  · intro j l u p;exact Nat.not_le.mpr l ((g j u).mp p).2
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

theorem State.together (l : h<i) (v : i≤r) (p : P (3*a+k+i)) :
    ∃ y, cut a c P (3*a+k+i) y ∧ State a c k m h r (duo a c P (3*a+k+i) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.wave.ev
  obtain ⟨j,d,y,e,q⟩ : ∃ j, j%2=0 ∧ ∃ y, ((i=j ∧ y=j-1) ∨ (i=j-1 ∧ y=j)) ∧ P (3*a+k+y) := by
    by_cases b : i%2=0
    · exact ⟨i,b,i-1,.inl ⟨rfl,rfl⟩,(B.wave.agree i l v b).mp p⟩
    exact ⟨i+1,by omega,i+1,.inr ⟨by omega,rfl⟩,(B.wave.agree _ (by omega) (by omega) (by omega)).mpr p⟩
  let T:=duo a c P (3*a+k+i) (3*a+k+y)
  have g (z) (v : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≠j ∧ z≠j-1 := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  refine ⟨_,⟨q,by unfold D;omega⟩,show State a c k m h r T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     ?_,?_,fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (g j (by omega)).mpr ⟨B.wave.full _ l u,by omega⟩
  · intro j l u e;rw [g _ (by omega),g _ (by omega),B.wave.agree j l u e]
    exact and_congr_right fun _=>by omega
  · intro x l u;unfold T;rw [duo_eq,B.d _ l u];unfold Gone D;omega
  · intro j v;unfold T;rw [duo_eq,B.q _ v];unfold Gone D;omega
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

theorem State.twice (l : 4*a≤x) (p : P x) :
    ∃ y, cut a c P x y ∧ State a c k m h r (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.cap _ p l
  have e:=B.ev;unfold ys at e
  obtain ⟨y,b,u,q,d⟩:=popOther (by omega) (by omega) p e
  let T:=duo a c P x y
  have cz (z) (l : z<4*a) : T z ↔ P z := by
    unfold T;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  refine ⟨_,⟨q,by unfold D;omega⟩,show State a c k m h r T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     fun z l u=>(cz _ (by omega)).trans (B.d _ l u),
     fun j v=>(cz _ (by omega)).trans (B.q _ v),
     fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (cz _ (by omega)).mpr (B.wave.full _ l u)
  · intro j l u e;rw [cz _ (by omega),cz _ (by omega)];exact B.wave.agree _ l u e
  have w:=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p q d.symm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ys T;unfold duo at w ⊢;omega

#print axioms State.shift
#print axioms State.together
#print axioms State.twice


end Quad
end
end Screen.DuoPass.FifthHigh

