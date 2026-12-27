import CoastPassHRillLaw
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

def Damped (a c k m:Nat) := ∀ {g h:Nat} {P:Board}, Room a c (3*a) P → 5≤g → g+3≤h → h≤m-2 →
  g%2=1 → h%2=0 → (∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠3 ∧ z≠g ∧ z≠k+h ∧ z≠k+m)) →
  (∀ z,P z→4*a<z→4*a+k+g<z ∧ z<4*a+k+h) → ys a k P%2=0 → ¬goodAt a c off P (3*a-1)

structure Flood (a c k m g h t:Nat) (P:Board) : Prop where
  f : Room a c (3*a) P
  l : 5≤g
  u : g+3≤h
  w : h≤m-2
  t0 : 3≤t
  t1 : t<g
  q : ∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠t ∧ z≠g ∧ z≠k+h ∧ z≠k+m)
  cap : ∀ z,P z→4*a<z→4*a+k+g<z ∧ z<4*a+k+h
  ev : ys a k P%2=0
  debt : hs a P%2=0

variable (s:Bounds a c k m) (p:Flood a c k m g h t P)
include s p

theorem Flood.a0 : P (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega

theorem Flood.match (l:3*a<x) (u:x<4*a) (px:P x)
    (ev:ys a k (cut a c P x)%2=0) : Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
  let R:=duo a c P x (4*a)
  have f:=CrestPass.kept s.toSize p.f (x:=x) (y:=4*a) (by omega) (by omega)
  have q (z) (u:z<a):R (3*a+z)↔z≠1 ∧ z≠2 ∧ z≠t ∧ z≠g ∧ z≠k+h ∧ z≠k+m ∧ 3*a+z≠x := by
    unfold R;rw [duo_eq,p.q _ (by omega)];unfold Gone D;omega
  have q0:R (3*a):=(q 0 (by omega)).mpr (by omega)
  have same:R (4*a) ↔ R (3*a+(k+m)) :=
    iff_of_false (fun z=>z.2 (.inl rfl)) (by rw [q _ (by omega)];omega)
  have e:=Narrow.two l (by omega) (by omega) (by omega) px (p.a0 s) (by omega) p.debt c
  refine ⟨px,⟨p.a0 s,by unfold D;omega⟩,?_⟩
  by_cases w:3*a+m<x ∧ x≤3*a+k
  · apply bareAny (P:=R) s f q0 _ (.inr (by rwa [Nat.add_assoc])) e
    · by_cases r:x=3*a+k
      · exact ⟨k-1,by omega,by omega,(q _ (by omega)).mpr (by omega)⟩
      exact ⟨k,by omega,by omega,(q _ (by omega)).mpr (by omega)⟩
    intro z b;apply Nat.le_of_not_gt;intro d;have :=p.cap _ b.1.1 d
    exact b.1.2 (by unfold D;omega)
  refine paired (P:=R) s f q0 (by rw [q _ (by omega)];omega)
    (fun z l u=>(q z (by omega)).mpr (by omega)) ?_ e ?_ same ?_
  · intro z v b;have :=p.cap _ v.1.1 b;omega
  · rw [popEq (Q:=cut a c P x) (by intro z l u;unfold R duo;apply and_iff_left;unfold D;omega)]
    exact ev
  intro t;have :=p.cap _ t.1.1 (by omega);omega

#print axioms Flood.match
end High
end
end Screen.DuoPass.Film
