import CrestPassFourFloor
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

theorem State.central (p : P x)
    (v : (x=3*a+t ∧ 2≤t ∧ t≤h-2 ∧ t≠4 ∧ (t=2 ∨ ¬P (3*a+k+r))) ∨
      (x=3*a+k+t ∧ 1≤t ∧ t<h)) :
    Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  let R:=duo a c P x (3*a+(m+1))
  have d (j) (u : j<a) : R (2*a+j) ↔ j≤k+r ∧ x≠2*a+j := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ j≠1 ∧ j≠4 ∧ x≠3*a+j ∧ j≠m+1 := by
    unfold R;rw [duo_eq,B.q _ u];unfold Gone D;omega
  have g (j) (l : 1≤j) (u : j≤m) : R (3*a+k+j) ↔ P (3*a+k+j) ∧ x≠3*a+k+j := by
    unfold R;rw [duo_eq]
    apply and_congr_right;intro p
    have jr : j≤r:=Nat.le_of_not_gt fun d=>B.top _ d u p
    have jh : j≠h:=by intro e;subst j;exact B.wave.miss p
    unfold Gone D;omega
  have commit (w : Tag) (e : Context.start 16 ∈ states w) (b : (w,Lake.blank,Lake.blank) ∈ arrows w)
      (z : Good (joint a k R) w r) : Loss a c off R := by
    refine check (w:=w) (p:=Lake.blank) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
      ?_ (by rw [show 2*a=2*a+0 by omega,d _ (by omega)];omega)
      ((q 0 (by omega)).mpr (by omega)) (by omega) B.u B.wave.en (sideLine s ?_ ?_) e b ?_ z
    · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
    · rw [slotLit,q _ (by omega),d _ (by omega)];omega
    · intro j l u;rw [slotBoth,q _ u,d _ (by omega)];omega
    intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),g _ (by omega) u,Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,fun p=>B.top _ l u p.1,by omega⟩
  refine ⟨p,⟨(B.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  rcases v with ⟨rfl,l,u,e,o⟩|⟨rfl,l,u⟩
  · rcases o with rfl|o
    · refine commit .side (by decide +kernel) (by decide +kernel) ?_
      apply Good.change (w:=.sidepair)
      · refine second B.wave ?_
        intro j l u
        exact glyph (by rw [q _ (by omega)];omega) (by rw [d _ (by omega),iff_true];omega)
          (by rw [g _ l (by omega)];exact and_iff_left (by omega))
          (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
      · intro j u;exact List.mem_cons_of_mem (.side,Lake.blank,Lake.blank) u
      exact fun _ u=>u
    refine commit .pp (by decide +kernel) (by decide +kernel) (shortUpper B.wave ⟨l,e⟩ u o ?_)
    intro j l u
    exact glyph (by rw [q _ (by omega)];omega) (by rw [d _ (by omega),iff_true];omega)
      (by rw [g _ l (by omega)];exact and_iff_left (by omega))
      (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
  · refine commit .side (by decide +kernel) (by decide +kernel) ?_
    apply Good.change (w:=.sidepair)
    · refine side B.wave l u ?_
      intro j l u
      exact glyph (by rw [q _ (by omega)];omega) (by rw [d _ (by omega),iff_true];omega)
        (by rw [g _ l (by omega)];apply and_congr_right;intro _;omega)
        (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
    · intro j u;exact List.mem_cons_of_mem (.side,Lake.blank,Lake.blank) u
    exact fun _ u=>u

theorem State.five (e : r=h) (p : P (2*a+k+r)) : Answer a c P (2*a+k+r) (3*a+k+5) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi
  let R:=duo a c P (2*a+k+r) (3*a+k+5)
  have d (j) (u : j<a) : R (2*a+j) ↔ j<k+r := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ j≠1 ∧ j≠4 := by
    unfold R;rw [duo_eq,B.q _ u];unfold Gone D;omega
  have g (j) (l : 1≤j) (u : j≤m) : R (3*a+k+j) ↔ j<r ∧ j≠5 := by
    unfold R;rw [duo_eq];unfold Gone D
    exact ⟨fun p=>by have :=p.2;omega,fun t=>⟨B.wave.full _ l (by omega),by omega⟩⟩
  refine ⟨p,⟨B.wave.full _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
  refine check (P:=R) (w:=.base) (p:=Lake.blank) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
    ?_ ((d 0 (by omega)).mpr (by omega)) ((q 0 (by omega)).mpr (by omega))
    (by omega) B.u B.wave.en (rightLine s ?_) (by decide +kernel) (by decide +kernel)
    ?_ (north (by omega) B.wave.en ?_)
  · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
  · intro j l u;rw [slotBoth,q _ (by omega),d _ (by omega)];omega
  · intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),g _ (by omega) u,Nat.add_assoc (2*a) k,d _ (by omega)]
    omega
  intro j l u
  exact glyph (q _ (by omega)) (by rw [d _ (by omega),iff_true];omega) (g _ l (by omega))
    (by rw [Nat.add_assoc,d _ (by omega)];omega)

#print axioms State.central
#print axioms State.five

end Quad
end
end Screen.DuoPass.FifthHigh

