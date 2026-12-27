import DuoPassWetWater
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers



open FifthHigh Narrow

namespace High
variable {h g : Nat}


variable (s:Bounds a c k m) (p:Bank a c k m g h t P)
include s p


theorem Bank.pair (e:g%2=1 ∧ h%2=0) (guard:Damped a c k m)
    (l:4*a+k<x) (px:P x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  let R:=duo a c P (3*a+1) x
  have :=p.cap _ px (by omega)
  refine ⟨p.one s,⟨px,by unfold D;omega⟩,Flood.loss s e guard (P:=R) (t:=t)
    ⟨kept s.toSize p.f (by omega) (by omega),p.l,p.u,p.w,p.t0,p.t1,?_,?_,?_,?_⟩⟩
  · intro z u;unfold R;rw [duo_eq,p.q z u];unfold Gone D;omega
  · intro z q u;have :=p.cap _ q.1.1 u;have :=q.1.2;unfold D at this;omega
  · have r:=popDrop (Q:=R) (by omega:4*a+k+1≤x) (by omega:x<5*a) px (by
      intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro q
      have :=p.cap _ q (by omega);unfold Gone D;omega)
    have :=p.ev;unfold ys at this ⊢;omega
  unfold R duo;rw [FifthHigh.extra (by omega)];unfold hs;rw [←toggle (by omega) (by omega) (p.one s) c]
  have :=p.debt;unfold hs at this;omega

theorem Bank.loss (e:g%2=1 ∧ h%2=0) (guard:Damped a c k m) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,px,r⟩
  by_cases l:x≤3*a
  · exact allLow s p.f (p.zero s) (p.one s) ((p.q _ (by omega)).mpr (by omega)) _ l ⟨px,r⟩
  by_cases l:x=3*a+1
  · subst x
    have :=p.ev;unfold ys at this
    obtain ⟨y,b,u,q⟩:=popPoint (by omega : pop P (4*a+k+1) (5*a)≠0)
    exact (p.pair s e guard (by omega) q).reject ⟨px,r⟩
  by_cases l:x<4*a
  · by_cases d:ys a k (cut a c P x)%2=0
    · exact (p.even s (by omega) l px d).reject ⟨px,r⟩
    exact (p.odd s (by omega) l px (by omega)).reject ⟨px,r⟩
  by_cases eq:x=4*a
  · subst x
    have v:P (4*a-2):=by rw [show 4*a-2=3*a+(k+(m-1)) by omega,p.q _ (by omega)];omega
    have d:ys a k (cut a c P (4*a-2))%2=1:=by
      unfold ys;rw [popEq (Q:=P) (by
        intro z l u;apply and_iff_left_of_imp;intro q;have :=p.cap _ q (by omega);unfold D;omega)]
      exact p.ev
    exact ((p.odd s (by omega) (by omega) v d).flip (by unfold D;omega)).reject ⟨px,r⟩
  rcases p.cap _ px (by omega) with rfl|d
  · have v:=(p.q (m+1) (by omega)).mpr (by omega)
    have d:ys a k (cut a c P (3*a+(m+1)))%2=0:=by
      unfold ys;rw [pop0 (by intro z l u q;exact q.2 (by unfold D;omega))]
    exact ((p.even s (by omega) (by omega) v d).flip (by unfold D;omega)).reject ⟨px,r⟩
  exact ((p.pair s e guard (by omega) px).flip (by unfold D;omega)).reject ⟨px,r⟩

#print axioms Bank.loss
end High
end
end Screen.DuoPass.Film
