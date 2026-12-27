import FanFifthBLate
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Dusk
variable (s : Bounds a c k m) (h : Dusk a c k m P)
include s h

theorem countDay : pop P (4*a+3) (5*a)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=s.odd
  have :=Bay.threeHoles (P:=P) (by omega : 4*a+3≤4*a+3) (by omega : 4*a+3<4*a+(m-1))
      (by omega : 4*a+(m-1)<4*a+k+3) (by omega : 4*a+k+3<5*a)
      (by intro z l u;rw [h.q _ (by omega)];omega)
  omega

theorem back (l:4*a+4<x) (u:x≤5*a) (p:P x) : Answer a c P (4*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (4*a+1) x
  have q (z) (l:4*a+2≤z) (u:z≤5*a) : R z ↔ P z ∧ z≠x := by
    unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have m : Narrow.Shore.Lower a c R := by
    refine ⟨holdDuo s (h.skin s).room (by omega) (by omega),
      fun z l u=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z p
    by_cases r:z≤4*a
    · exact .inl r
    have :=(h.q _ (by omega)).mp p.1.1;have v:=p.1.2;unfold D at v;omega
  refine ⟨(h.skin s).head,⟨p,by unfold D;omega⟩,m.mirror s (Narrow.Shore.shells s) ?_ ?_⟩
  · intro z l u e low
    have high : z≤4 := Nat.le_of_not_gt (fun t=>low 4 (by omega) t
      ((q _ (by omega) (by omega)).mpr ⟨(h.q _ (by omega)).mpr (by omega),by omega⟩))
    have :=(h.q _ (by omega)).mp e.1.1;omega
  have d:=popDrop (Q:=R) (by omega : 4*a+2≤x) (by omega : x<5*a+1) p
    (fun z l u=>q _ l (by omega))
  rw [grow P (by omega),bit1 ((h.q _ (by omega)).mpr (by omega) : P (5*a)),
      Rim.popAdd P (j:=4*a+3) (by omega) (by omega),pop0 (P:=P) (l:=4*a+2) (by
        intro z l u e;have :=(h.q z (by omega)).mp e;omega)] at d
  change pop R (4*a+2) (5*a+1)%2=0
  have :=h.countDay s;omega

theorem four : ¬goodAt a c off P (4*a+4) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  rintro ⟨p,r⟩
  let R:=cut a c P (4*a+4)
  let T:=duo a c P (4*a+4) (5*a)
  have g:R (5*a):=⟨(h.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have awake:¬goodAt a c off T (4*a-1):=by
    rintro ⟨q,t⟩
    have eq:cut a c R (4*a-1)=cut a c T (4*a-1):=by
      funext z;apply propext
      refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
      by_cases l:z≤4*a
      · unfold D;omega
      have b:=p.2;have :=(h.q _ (by omega)).mp p.1.1;unfold D at b ⊢;omega
    exact (Interval.recursion.mp r).2 ⟨_,q.1,show Loss a c off (cut a c R (4*a-1)) by rwa [eq]⟩
  have cap (z) (p:T z) : z≤5*a+1 := by
    by_cases r:z≤4*a
    · omega
    have :=(h.q _ (by omega)).mp p.1.1;omega
  have eq(z)(l:4*a<z)(u:z≤5*a+1) : T z ↔ P z ∧ z≠4*a+4 ∧ z≠5*a := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have e:=Middle.budget s (P:=T) (x:=0) (fun z l u _=>(eq z (by omega) (by omega)).mpr
    ⟨(h.q z (by omega)).mpr (by omega),by omega,by omega⟩)
  have sk:=h.skin s
  refine (Interval.recursion.mp r).2 ⟨_,g,Solid.loss (P:=T) s (forkLaw s)
    ⟨⟨⟨⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩,
      fun z p l=>False.elim (by have :=cap z p;omega)⟩,
      (eq _ (by omega) (by omega)).mpr ⟨sk.head,by omega,by omega⟩,
      fun e=>sk.miss e.1.1,(eq _ (by omega) (by omega)).mpr ⟨sk.point,by omega,by omega⟩⟩,
      fun p=>p.2 (.inl rfl),cap,?_,by omega⟩,.inr ?_,awake,fun _ _ _ _ _=>
        .inr ⟨(eq _ (by omega) (by omega)).mpr ⟨(h.q _ (by omega)).mpr (by omega),by omega,by omega⟩,fun _=>e⟩⟩⟩
  · have d:=popDrop (Q:=T) (by omega : 4*a+3≤4*a+4) (by omega : 4*a+4<5*a) p (by
      intro z l u;rw [eq _ (by omega) (by omega),and_iff_left (by omega : z≠5*a)])
    have :=h.countDay s;omega
  unfold Middle.late
  rw [popfull (by intro z l u;rw [eq _ (by omega) (by omega),h.q _ (by omega)];omega)]
  omega
end Dusk
end Ends
end
end Screen.DuoPass.FanFifth
