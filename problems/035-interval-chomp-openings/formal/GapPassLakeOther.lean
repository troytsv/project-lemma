import GapPassLakeFloor
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}


variable (s : Bounds a c k m) (B : Pattern a c k m h r P)
include s B

theorem Pattern.wallReply (l : 2≤t) (u : t<r) (p : P (2*a+k+t)) :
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
  refine Bay.read (P:=R) (w:=.dk) (p:=Lake.blank) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr (by omega))
    (by omega) B.u B.wave.en (darkLine s ?_ ?_) (normal (.inl (onB.mpr ((q 2 (by omega)).mpr (by omega))))) (by decide +kernel) (by decide +kernel)
    ?_ (wall (by omega) B.wave.en l u ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · rw [slotDark,q _ (by omega),d _ (by omega)];omega
  · intro j l u;rw [slotBoth,q _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,g _ (by omega) u,by omega⟩
  intro j l u
  exact glyphAlt (by rw [q _ (rangeTw (by omega) (by omega))];unfold tw; repeat' first|omega|split) (by rw [d _ (by omega),iff_true];omega)
    (by rw [iff_false];exact g _ l (by omega)) (by rw [Nat.add_assoc,d _ (by omega)];omega)

theorem Pattern.edgeReply (l : 3≤t) (u : t≤r-2) (p : P (3*a+t)) (z : P (3*a+k+r)) :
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
  have e:=B.wave.ev
  have ne:=(B.q _ (by omega)).mp p
  refine ⟨p,⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  refine Bay.read (P:=R) (w:=.d9) (p:=lastN) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr (by omega))
    (by omega) B.u B.wave.en (z:=6) ?_ (normal (.inl (onB.mpr ((q 2 (by omega)).mpr (by omega))))) (by decide +kernel) (by decide +kernel)
    ?_ (diagonal (t:=tw t) (by omega) B.wave.en ⟨by unfold tw;repeat' first|omega|split,by unfold tw;repeat' first|omega|split⟩ (by unfold tw;repeat' first|omega|split) ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · intro i e;apply Dawn.downOut;intro j l u;rw [slotLit,q _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,lastN,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),g _ (by omega) u,Nat.add_assoc (2*a) k,d _ (by omega)]
    omega
  intro j l u
  exact glyphAlt (by rw [q _ (rangeTw (by omega) (by omega))];unfold tw;repeat' first|omega|split) (by rw [d _ (by omega)];omega) (g _ l (by omega))
    (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)

#print axioms Pattern.edgeReply
#print axioms Pattern.wallReply

end Bay
end
end Screen.DuoPass.FifthHigh
