import ZeroPassShearGap
import CoastPassHValley
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}


theorem firstOdd (s:Bounds a c k m) (f:Room a c (3*a) P)
    (q0:P (3*a)) (q1:¬P (3*a+1)) (qk:P (3*a+(k-1))) (a0:P (4*a))
    (hm:¬P (3*a+(k+m))) (cap:∀ z,P z→z≤4*a)
    (h:hs a P%2=0) (r:AtEnd.First a j P) (u:j≤m) (vr:reserve a k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have reply (x) (l:3*a<x) (u:x<4*a) (p:P x) : Answer a c P x (4*a) := by
    let R:=duo a c P x (4*a)
    refine ⟨p,⟨a0,by unfold D;omega⟩,bareAny (P:=R) s
      (CrestPass.kept s.toSize f (by omega) (by omega)) ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩
      (fun y p=>cap _ p.1.1) (.inr ?_)
      (Narrow.two l (by omega) (by omega) (by omega) p a0 (by omega) h c) ?_⟩
    · rw [Nat.add_assoc];exact iff_of_false (fun p=>p.2 (.inl rfl)) (fun p=>hm p.1.1)
    obtain ⟨z,l,u,e,p⟩:=vr x
    exact ⟨z,l,u,⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases e:x=3*a-1
  · subst x;exact AtEnd.low s f q0 q1 qk r u ⟨p,d⟩
  by_cases l:x≤3*a
  · exact Slant.floor s f q0 q1 a0 qk (by intro y w l;have :=cap y w;omega) l e ⟨p,d⟩
  by_cases w:x=4*a
  · subst x
    exact ((reply _ (by omega) (by omega) qk).flip (by unfold D;omega)).reject ⟨p,d⟩
  exact (reply x (by omega) (by have :=cap x p;omega) p).reject ⟨p,d⟩

variable {h:Nat}
structure Rill (a c k m g h:Nat) (P:Board) : Prop where
  f : Room a c (3*a) P
  l : 2≤g
  u : g+2≤h
  w : h≤m-2
  q : ∀ z,z≤a→(P (3*a+z) ↔ z≠1 ∧ z≠g ∧ z≠k+h ∧ z≠k+m)
  cap : ∀ z,P z→4*a<z→4*a+k+g<z ∧ z<4*a+k+h
  ev : ys a k P%2=0

variable (s:Bounds a c k m) (p:Rill a c k m g h P)
include s p

theorem Rill.debt : hs a P%2=0:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w
  unfold hs
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
    popfull (l:=1) (by intro t l u;rw [CrestPass.hole,p.q _ (by omega)];omega),
    FanFifth.threePop (by omega:2≤g) (by omega) (by omega:2≤k+h) (by omega)
      (by omega) (by omega:2≤k+m) (by omega) (by omega) (by omega)
      (by intro z l u;rw [CrestPass.hole,p.q _ (by omega)];omega)]

theorem Rill.a0 : P (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w
  rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega

theorem Rill.match (l:3*a<x) (u:x<4*a) (px:P x)
    (ev:ys a k (cut a c P x)%2=0) : Answer a c P x (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w
  let R:=duo a c P x (4*a)
  have f:=CrestPass.kept s.toSize p.f (x:=x) (y:=4*a) (by omega) (by omega)
  have q (z) (u:z<a):R (3*a+z)↔z≠1 ∧ z≠g ∧ z≠k+h ∧ z≠k+m ∧ 3*a+z≠x := by
    unfold R;rw [duo_eq,p.q _ (by omega)];unfold Gone D;omega
  have q0:R (3*a):=(q 0 (by omega)).mpr (by omega)
  have same:R (4*a) ↔ R (3*a+(k+m)) :=
    iff_of_false (fun z=>z.2 (.inl rfl)) (by rw [q _ (by omega)];omega)
  have e:=Narrow.two l (by omega) (by omega) (by omega) px (p.a0 s) (by omega) (p.debt s) c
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

#print axioms firstOdd
#print axioms Rill.match
end
end Screen.DuoPass.Film.High
