import FanFifthEFrame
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
theorem twin (t : ∀ z,duo a c P (4*a+1) (5*a-2) z → z<6*a) :
    Loss a c off (duo a c P (4*a+1) (5*a-2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd;have :=h.e
  let R:=duo a c P (4*a+1) (5*a-2)
  have q (z) (l : 4*a<z) (u:z<6*a) : R z ↔ 4*a+3≤z ∧ z≤5*a ∧ z≠4*a+i ∧ z≠5*a-2 := by
    unfold R duo cut D;rw [h.pts _ l u];omega
  have g:Narrow.Shore.Lower a c R:=by
    have f:=after (y:=5*a-2) (x:=4*a+1) s h.f (by omega) (by omega)
    refine ⟨⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩,fun z l u=>f.haveAt _ (by omega) (by omega),?_⟩
    intro z p;by_cases b:z≤4*a
    · exact .inl b
    have :=(q _ (by omega) (t _ p)).mp p;omega
  refine Narrow.Shore.Lower.aligned (P:=R) s g ⟨4*a+m+1,by omega,by omega,(q _ (by omega) (by omega)).mpr (by omega)⟩ ?_ ?_
  · rw [Rim.popAdd _ (j:=5*a-2) (by omega) (by omega),
      Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
      pop0 (r:=4*a+3) (by intro z l u p;have :=(q _ (by omega) (by omega)).mp p;omega)]
    have :=puncture (P:=R) (j:=4*a+i) (by omega : 4*a+3≤4*a+i) (by omega : 4*a+i<5*a-2)
      (by intro z l u;rw [q _ (by omega) (by omega)];omega)
    have :=puncture (P:=R) (j:=5*a-2) (by omega : 5*a-2≤5*a-2) (by omega : 5*a-2<5*a+1)
      (by intro z l u;rw [q _ (by omega) (by omega)];omega)
    omega
  intro j l u
  by_cases b : m-1≤j
  · by_cases d:j=m
    · subst j;left
      rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
        pop0 (by intro z l u p;have :=(q _ (by omega) (by omega)).mp p;omega)]
      have :=puncture (P:=R) (j:=4*a+i) (by omega : 4*a+3≤4*a+i) (by omega : 4*a+i<4*a+m)
        (by intro z l u;rw [q _ (by omega) (by omega)];omega)
      omega
    right;rw [popfull (by intro z l u;exact (q _ (by omega) (by omega)).mpr (by omega))];omega
  by_cases e:j%2=0
  · right
    have :=puncture (P:=R) (j:=5*a-2) (by omega : 4*a+k+j+1≤5*a-2) (by omega : 5*a-2<5*a+1)
      (by intro z l u;rw [q _ (by omega) (by omega)];omega)
    omega
  left
  have :=puncture (P:=R) (j:=4*a+2) (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2<4*a+j)
    (by intro z l u;rw [q _ (by omega) (by omega)];omega)
  omega

theorem slotOne (t : ∀ z,duo a c P (5*a+1) (3*a+2) z → z<6*a) :
    Loss a c off (duo a c P (5*a+1) (3*a+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.e
  let R:=duo a c P (5*a+1) (3*a+2)
  have full (z) (l:4*a+k+3≤z) (u:z≤5*a) : R z :=
    ⟨⟨(h.pts _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine Stop.loss (P:=R) s ⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩ ?_
    ⟨⟨(h.pts _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ?_ (full _ (by omega) (by omega)) ?_
  · intro j l;unfold R duo cut D;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
  · intro z p;by_cases b:z≤4*a
    · omega
    have :=(h.pts _ (by omega) (t _ p)).mp p.1.1;have :=p.1.2;have :=p.2;unfold D at *;omega
  rw [popfull (by intro z l u;exact full _ l (by omega))];omega
#print axioms twin
#print axioms slotOne
end Mount
end Ends
end
end Screen.DuoPass.FanFifth
