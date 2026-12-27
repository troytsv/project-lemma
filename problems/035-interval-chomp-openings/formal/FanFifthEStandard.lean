import FanFifthEShort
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
namespace Mount
variable (s : Bounds a c k m) (h : Mount a c m i P)
include s h
theorem stem (sh : Shear a c k m) (j : Nat) (l:2≤j) (u:j<m) :
    Loss a c off (duo a c P (4*a+k+j) (4*a-1)) ↔ j=3 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.e
  refine sh h.e l u ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩ ?_
  intro z w
  by_cases b:z≤4*a
  · unfold duo cut D;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
  by_cases d:z<6*a
  · unfold duo cut D;rw [h.pts _ (by omega) d];omega
  unfold duo cut D;omega

theorem usual (sh : Shear a c k m) (l:4*a+i<x) (u:x<5*a)
    (n:x≠4*a+k+3) (v : x≤5*a+i-m) :
    Loss a c off (duo a c P x (5*a)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.e;have :=s.e;have :=s.odd
  let R:=duo a c P x (5*a)
  have cap (z) (p:R z) : z≤5*a+1:= by
    by_cases t:z≤4*a
    · omega
    have b:=h.top _ p.1.1
    have r : z<6*a → (z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+i) ∨ z=6*a+i-m:=fun b=>(h.pts _ (by omega) b).mp p.1.1
    have :=p.1.2;have :=p.2;unfold D at *;omega
  have eq(z) (v:4*a<z) (b:z≤5*a+1) : R z ↔ z≠4*a+2 ∧ z≠4*a+i ∧ z≠x ∧ z≠5*a := by
    unfold R duo cut D;rw [h.pts _ v (by omega)];omega
  have sk:Skin a c k m R:=⟨⟨after s h.f (by omega) (by omega),fun z p l=>by have :=cap z p;omega⟩,
    (eq _ (by omega) (by omega)).mpr (by omega),
    fun q=>((eq _ (by omega) (by omega)).mp q).1 rfl,(eq _ (by omega) (by omega)).mpr (by omega)⟩
  have odd : pop R (4*a+3) (5*a)%2=1 := by
    rw [Rim.popAdd _ (j:=x) (by omega) (by omega)]
    have :=puncture (P:=R) (j:=4*a+i) (by omega : 4*a+3≤4*a+i) l (by
      intro z l u;rw [eq _ (by omega) (by omega)];omega)
    have :=puncture (P:=R) (j:=x) (Nat.le_refl x) u (by
      intro z l u;rw [eq _ (by omega) (by omega)];omega)
    omega
  refine Solid.loss s (forkLaw s) (plain (P:=R) s sk cap (fun q=>q.2 (.inl rfl)) odd (x:=x)
    (by intro z l u;rw [eq _ (by omega) (by omega)];omega) ?_)
  by_cases b:4*a+k+2≤x ∧ x<5*a-1
  · have p:=h.stem s sh (x-(4*a+k)) (by omega) (by omega)
    rw [show 4*a+k+(x-(4*a+k))=x by omega] at p
    have d : cut a c R (4*a-1)=duo a c P x (4*a-1):=by
      funext z;apply propext
      exact ⟨fun p=>⟨p.1.1,p.2⟩,fun p=>⟨⟨p.1,by have :=p.2;unfold D at *;omega⟩,p.2⟩⟩
    rintro ⟨_,w⟩
    rw [d] at w
    have :=p.mp w;omega
  exact screenLast s sk.toLand (fun z l u=>(eq _ (by omega) (by omega)).mpr (by omega))

#print axioms usual
end Mount
end Ends
end
end Screen.DuoPass.FanFifth
