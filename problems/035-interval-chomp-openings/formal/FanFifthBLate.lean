import FanFifthBTall
import CoastPassPocket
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

variable {t g z : Nat}
structure Dusk (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (4*a+1) P
  q : ∀ z,4*a<z → (P z ↔ z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+3 ∧ z≠4*a+(m-1) ∧ z≠4*a+k+3)

namespace Dusk
variable (s : Bounds a c k m) (h : Dusk a c k m P)
include s h

theorem skin : Skin a c k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  exact ⟨⟨h.f,fun z p l=>by have :=(h.q _ (by omega)).mp p;omega⟩,
    (h.q _ (by omega)).mpr (by omega),fun p=>by have :=(h.q _ (by omega)).mp p;omega,
    (h.q _ (by omega)).mpr (by omega)⟩

theorem endMove (e:g=a ∨ g=a-1) : Answer a c P (3*a+g) (3*a+(k+4)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=s.odd
  let R:=duo a c P (3*a+g) (3*a+(k+4))
  have p:=h.f.haveAt (3*a+g) (by omega) (by omega)
  have y:=h.f.haveAt (3*a+(k+4)) (by omega) (by omega)
  have fq(i) (v:i≤a) : R (3*a+i) ↔ face k m g 0 i := by
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold face Gone D;omega
  have cap(z)(p:R z) : z<4*a+(k+3) := by
    by_cases l:z≤4*a
    · omega
    have :=(h.q _ (by omega)).mp p.1.1
    have d:=p.2;unfold D at d;omega
  have q(z)(l:4*a<z)(u:z<4*a+(k+3)) : R z ↔ z≠4*a+2 ∧ z≠4*a+3 ∧ z≠4*a+(m-1) := by
    unfold R;rw [duo_eq,h.q _ l];unfold Gone D;omega
  have even : Narrow.even a P := by
    unfold Narrow.even
    rw [pop0 (fun z l u t=>t (h.f.haveAt _ (by omega) (by omega)))]
  refine ⟨p,⟨y,by unfold D;omega⟩,Jet.tall (g:=g) (P:=R) s
    ⟨⟨⟨holdDuo s (h.skin s).room (by omega) (by omega),cap,?_⟩,
      (fq 0 (by omega)).mpr (by unfold face;omega),(fq 1 (by omega)).mpr (by unfold face;omega),
      (fq 5 (by omega)).mpr (by unfold face;omega),
      Narrow.two (by omega) (by omega) (by omega) (by omega) p y (by omega) even c,
      fun j l u _=>(fq j (by omega)).mpr (by unfold face;omega)⟩,
      .inl rfl,e,fq,fun d=>False.elim (d rfl)⟩⟩
  intro j v
  unfold stop at v
  by_cases n:j=1
  · rw [pop0 (by intros;omega)]
  by_cases l:j<m
  · have :=Bay.twoHoles (P:=R) (by omega : 4*a+1≤4*a+2) (by omega : 4*a+2<4*a+3)
      (by omega : 4*a+3<4*a+j)
      (by intro z l u;rw [q _ (by omega) (by omega)];omega)
    omega
  have :=Bay.threeHoles (P:=R) (by omega : 4*a+1≤4*a+2) (by omega : 4*a+2<4*a+3)
      (by omega : 4*a+3<4*a+(m-1)) (by omega : 4*a+(m-1)<4*a+j)
      (fun z l u=>q _ (by omega) (by omega))
  omega
#print axioms endMove
end Dusk
end Ends
end
end Screen.DuoPass.FanFifth
