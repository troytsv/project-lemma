import DuoPassNestLoom
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

namespace Loom
variable (s:Bounds a c k m) (h:Loom a c k m i P)
include s h


def Wing (v i x y : Nat) := v+2≤x ∧ x<v+i ∧ v+2≤y ∧ y<v+i ∧
    ((x-v)%2=0 ∧ y=x+1 ∨ (y-v)%2=0 ∧ x=y+1)

def Duo (a k i x y : Nat) := Wing (3*a) i x y ∨ Wing (4*a) i x y ∨
  4*a+k+(i+1)<x ∧ x<5*a ∧ 4*a+k+(i+1)<y ∧ y<5*a ∧ x≠y

theorem keep (p:P x) (q:P y) (r:Duo a k i x y) : Loom a c k m i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  unfold Duo Wing at r
  let T:=duo a c P x y
  have eq (z) (l:i≤z) (u:z<a) : T (3*a+z) ↔ P (3*a+z) := by
    unfold T;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have yEq : ys a k T%2=ys a k P%2:=by
    by_cases top:4*a+k<x
    · have d:=(Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c).2.2
        (4*a+k+1) (5*a) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold ys T;omega
    unfold ys;apply congrArg (·%2);apply popEq
    intro z l u;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro q
    have :=h.cap z q;unfold Gone D;omega
  have d:hs a T%2=1 := by
    have e:=h.par
    by_cases b:x<4*a
    · have q':cut a c P x y:=⟨q,by unfold D;omega⟩
      unfold hs T duo
      rw [←toggle (by omega) (by omega) q' c,←toggle (by omega) (by omega) p c]
      unfold hs at e;omega
    unfold hs;rw [popEq (Q:=CrestPass.hole a P) (by
      intro z l u;unfold CrestPass.hole T;rw [duo_eq,and_iff_left (by unfold Gone D;omega)])]
    exact e
  refine ⟨kept s.toSize h.f (by omega) (by omega),h.il,h.iu,h.ie,
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun p=>h.gap p.1.1,⟨⟨h.tip,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ p=>h.cap _ p.1.1,d,?_,?_,?_⟩
  · intro j l u e;rw [duo_eq,duo_eq,h.xp j l u e]
    exact and_congr_right fun _=>by unfold Gone D;omega
  · intro j l u e;rw [duo_eq,duo_eq,h.qp j l u e]
    exact and_congr_right fun _=>by unfold Gone D;omega
  change Form a k m i T
  unfold Form;rw [yEq]
  rcases h.v with ⟨e,b,l,d,u,g,bits⟩|⟨e,b|⟨z,v,u,d,bits⟩⟩
  · exact .inl ⟨e,b,l,d,u,g,fun j a u=>(eq j a u).trans (bits j a u)⟩
  · exact .inr ⟨e,.inl (fun p=>b p.1.1)⟩
  exact .inr ⟨e,.inr ⟨z,v,u,d,fun j a u=>(eq j a u).trans (bits j a u)⟩⟩

theorem left (l:i≤j) (u:j<a) (p:P (3*a+j))
    (e:ys a k (cut a c P (3*a+j))%2=0) : Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  let R:=duo a c P (3*a+j) (4*a+1)
  have z : cut a c P (3*a+j) (4*a+1):=⟨h.tip,by unfold D;omega⟩
  have f:Room a c (3*a) R:=kept s.toSize h.f (by omega) (by omega)
  have a₀:R (3*a):=⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have a₁:R (3*a+1):=⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩
  have high (t) (q:R t) : t<4*a ∨ 4*a+2≤t ∧ t<4*a+i ∨ 4*a+k<t ∧ t<5*a := by
    have :=h.cap _ q.1.1;have :=q.2;unfold D at this;omega
  have ev : hs a R%2=0 := by
    unfold R duo
    rw [FifthHigh.extra (by omega),Dawn.dual s p (by omega) u];have :=h.par;omega
  have le : pop R (4*a+2) (4*a+m+1)%2=0 := by
    rw [Rim.popAdd R (j:=4*a+i) (by omega) (by omega),
      pop0 (l:=4*a+i) (by intro z l u p;have :=high _ p;omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.xp.parity (by omega) h.ie
  refine ⟨p,z,?_⟩
  by_cases y:∃ t,4*a+k<t ∧ t<5*a ∧ R t
  · obtain ⟨t,l,u,w⟩:=y
    refine bothFree s (pureY s) f a₀ a₁ (fun _ p=>by have :=high _ p;omega)
      le ?_ ev (fun j l u=>Islands.down s f w (by omega) (by unfold D;omega))
      ⟨i+1,by omega,by omega,fun p=>h.gap p.1.1⟩
    rw [popEq (Q:=cut a c P (3*a+j)) (by intro t l u;exact and_iff_left (by unfold D;omega))]
    exact e
  obtain ⟨b,g⟩:=h.stock s
  refine xEven s f a₀ a₁ ?_ le ev ?_
  · intro t q;rcases high _ q with z|w|w
    · omega
    · omega
    exact False.elim (y ⟨_,w.1,w.2,q⟩)
  apply maxTwo (i:=b) (j:=j)
  intro t l u v;by_cases z:t=b ∨ t=j
  · exact z
  exact False.elim (v ⟨⟨g _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
end Loom
#print axioms Loom.keep
#print axioms Loom.left
end Nest
end
end Screen.DuoPass.Film
