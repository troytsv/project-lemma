import CrestPassShadeV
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

theorem State.wallReply (l : 2≤t) (u : t<r) (p : P (2*a+k+t)) :
    Answer a c P (2*a+k+t) (2*a+k) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  let R:=duo a c P (2*a+k+t) (2*a+k)
  have d (j) (u : j<a) : R (2*a+j) ↔ j≤k+r ∧ j≠k ∧ j≠k+t := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ Q j ∧ j<k := by
    unfold R;rw [duo_eq,B.q _ u];apply and_congr_right;intro _;unfold Gone D;omega
  have g (j) (v : 1≤j) (u : j≤m) : ¬R (3*a+k+j) := fun p=>p.2 (by unfold D;omega)
  refine ⟨p,⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  refine check (P:=R) (w:=.dk) (p:=Lake.blank) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr ⟨B.run.zero,by omega⟩)
    (by omega) B.u B.wave.en (darkLine s ?_ ?_) (by decide +kernel) (by decide +kernel)
    ?_ (wall B.run (by omega) B.wave.en l u ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · rw [slotDark,q _ (by omega),B.run.hi _ (by omega),d _ (by omega)];omega
  · intro j l u;rw [slotBoth,q _ (by omega),B.run.hi _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),B.run.hi _ (by omega),d _ (by omega),Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,g _ (by omega) u,by omega⟩
  intro j l u
  exact glyph (by rw [q _ (by omega)];exact and_iff_left (by omega)) (by rw [d _ (by omega),iff_true];omega)
    (by rw [iff_false];exact g _ l (by omega)) (by rw [Nat.add_assoc,d _ (by omega)];omega)

theorem State.edgeReply (l : b≤t) (u : t≤r-2) (p : P (3*a+t)) (z : P (3*a+k+r)) :
    Answer a c P (3*a+t) (2*a+(r-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  let R:=duo a c P (3*a+t) (2*a+(r-1))
  have d (j) (u : j<a) : R (2*a+j) ↔ j≤k+r ∧ j≠r-1 := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ Q j ∧ j≠t ∧ j<r-1 := by
    unfold R;rw [duo_eq,B.q _ u];apply and_congr_right;intro _;unfold Gone D;omega
  have g (j) (v : 1≤j) (u : j≤m) : R (3*a+k+j) ↔ j=r := by
    unfold R;rw [duo_eq];unfold Gone D
    exact ⟨fun p=>by have : j≤r:=Nat.le_of_not_gt fun d=>B.top _ d u p.1;have :=p.2;omega,
      fun e=>by subst j;exact ⟨z,by omega⟩⟩
  have ne:=(B.q _ (by omega)).mp p
  refine ⟨p,⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  refine check (P:=R) (w:=.d9) (p:=lastN) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr ⟨B.run.zero,by omega,by omega⟩)
    (by omega) B.u B.wave.en (z:=6) ?_ (by decide +kernel) (by decide +kernel)
    ?_ (diagonal B.run (by omega) B.wave.en ⟨l,(B.run.hi t l).mp ne⟩ u ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · intro i e;apply Dawn.downOut;intro j l u;rw [slotLit,q _ (by omega),B.run.hi _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,lastN,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),B.run.hi _ (by omega),d _ (by omega),g _ (by omega) u,Nat.add_assoc (2*a) k,d _ (by omega)]
    omega
  intro j l u
  exact glyph (q _ (by omega)) (by rw [d _ (by omega)];omega) (g _ l (by omega))
    (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)

#print axioms State.edgeReply
#print axioms State.wallReply


end Shade
end
end Screen.DuoPass.FifthHigh

