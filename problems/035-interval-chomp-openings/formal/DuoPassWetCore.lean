import DuoPassWetPlay
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers



open FifthHigh Narrow

variable {h:Nat}

theorem wetReply (s:Bounds a c k m) (g:High.Damped a c k m) (f:Room a c (3*a) P)
    (l:4≤i) (u:i+4≤h) (w:h≤m-2) (e:i%2=0) (o:h%2=0)
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠i+1 ∧ z≠k+h ∧ z≠k+m))
    (cap:∀ z,P z→4*a<z→z<4*a+i ∨ 4*a+k+(i+1)<z ∧ z<4*a+k+h)
    (head:P (4*a+1)) (ev:ys a k P%2=1) (b:3≤t) (d:t≤i) :
    Answer a c P (3*a+t) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have px:=(q t (by omega)).mpr (by omega)
  have py:cut a c P (3*a+t) (3*a+2):=⟨(q 2 (by omega)).mpr (by omega),by unfold D;omega⟩
  let R:=duo a c P (3*a+t) (3*a+2)
  have debt:hs a P=3:=by
    refine FanFifth.threePop (x:=i+1) (y:=k+h) (u:=k+m) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro z l u;rw [CrestPass.hole,q _ (by omega)];omega
  refine ⟨px,py,High.Bank.loss s (g:=i+1) (h:=h) (t:=t) (P:=R) ?_ ⟨by omega,o⟩ g⟩
  refine ⟨kept s.toSize f (by omega) (by omega),by omega,by omega,w,b,by omega,?_,?_,
    ⟨⟨head,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩
  · intro z u;unfold R;rw [duo_eq,q _ u];unfold Gone D;omega
  · intro z v l;have :=cap z v.1.1 l;have :=v.2;unfold D at this;omega
  · unfold ys;rw [popEq (Q:=P) (by
      intro z l u;unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro v
      have :=cap z v (by omega);unfold Gone D;omega)]
    exact ev
  unfold hs R duo
  rw [←toggle (by omega) (by omega) py c,←toggle (by omega) (by omega) px c]
  unfold hs at debt;omega

#print axioms wetReply
end
end Screen.DuoPass.Film
