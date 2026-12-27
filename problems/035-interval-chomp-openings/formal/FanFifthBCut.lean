import FanFifthBThin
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
theorem Band.take (s : Bounds a c k m) (b : Band a c k m P)
    (u:3*a≤x) (v:3*a≤y)
    (p:stop k m j)
    (g:∀ z,P z → 4*a<z → (¬Gone a c x y z ↔ z<4*a+j)) :
    Band a c k m (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨holdDuo s b.f u v,fun z t=>b.top _ t.1.1,?_⟩
  intro i r
  by_cases d:i≤j
  · rw [popEq (Q:=P) (by intro z l h;rw [duo_eq];exact and_iff_left_of_imp fun e=>(g z e (by omega)).mpr (by omega))]
    exact b.slots _ r
  have : 1≤j := by unfold stop at p;omega
  rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
    pop0 (l:=4*a+j) (by intro z l h e;rw [duo_eq] at e;have :=(g z e.1 (by omega)).mp e.2;omega),
    popEq (Q:=P) (by intro z l h;rw [duo_eq];exact and_iff_left_of_imp fun e=>(g z e (by omega)).mpr h)]
  exact b.slots _ p

theorem Jet.trim (s : Bounds a c k m) (b : Jet a c k m 0 g P)
    (w:okay k m t) (d:t≠0) :
    Answer a c P (3*a+t) (3*a+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e; have :=b.e
  have o:=w;unfold okay at o
  have p:= (b.q t (by omega)).mpr (by unfold face;omega)
  have q:= (b.q m (by omega)).mpr (by unfold face;omega)
  let R:=duo a c P (3*a+t) (3*a+m)
  have qr (i) (v:i≤a) : R (3*a+i) ↔ face k m g t i := by
    unfold R;rw [duo_eq,b.q i v];unfold face Gone D;omega
  have cp (z) (h:P z) (l:4*a<z) : ¬Gone a c (3*a+t) (3*a+m) z ↔ z<4*a+min m t := by
    have :=b.top _ h;unfold Gone D;omega
  have st : stop k m (min m t) := by unfold stop;omega
  refine ⟨p,⟨q,by unfold D;omega⟩,Jet.thin s (t:=t) (g:=g)
      ⟨⟨b.toBand.take s (by omega) (by omega) st cp,
        (qr 0 (by omega)).mpr (by unfold face;omega),(qr 1 (by omega)).mpr (by unfold face;omega),
        (qr 5 (by omega)).mpr (by unfold face;omega),
        Narrow.two (by omega) (by omega) (by omega) (by omega) p q (by omega) b.even c,
        fun i l u h=>(qr i (by omega)).mpr (by unfold face;omega)⟩,
        w,b.e,qr,?_⟩ d⟩
  intro _ z h
  by_cases l:4*a<z
  · rw [duo_eq] at h
    have :=(cp _ h.1 l).mp h.2;omega
  omega

end Ends
end
end Screen.DuoPass.FanFifth
