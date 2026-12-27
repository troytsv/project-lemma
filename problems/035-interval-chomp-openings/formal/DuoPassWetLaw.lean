import DuoPassWetRise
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


theorem Flood.loss (s:Bounds a c k m) (e:g%2=1 ∧ h%2=0)
    (guard:Damped a c k m) (p:Flood a c k m g h t P) : Loss a c off P := by
  induction n:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u;have :=p.w;have :=p.t0;have :=p.t1
    have q0:P (3*a):=(p.q 0 (by omega)).mpr (by omega)
    have q1:¬P (3*a+1):=by rw [p.q _ (by omega)];omega
    have qk:=(p.q (k-1) (by omega)).mpr (by omega)
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,px,z⟩
    by_cases b:x=3*a-1
    · subst x
      by_cases r:t≠3
      · exact AtEnd.low (j:=3) s p.f q0 q1 qk
          ⟨by omega,rfl,(p.q _ (by omega)).mpr (by omega),
            by intro z l u;rw [p.q _ (by omega)];omega⟩ (by omega) ⟨px,z⟩
      have : t=3:=by omega
      subst t
      exact guard p.f (by omega) p.u p.w (by omega) (by omega) p.q p.cap p.ev ⟨px,z⟩
    by_cases l:x≤3*a
    · exact Slant.floor s p.f q0 q1 (p.a0 s) qk
        (fun z w l=>by have :=p.cap z w l;omega) l b ⟨px,z⟩
    by_cases top:4*a<x
    · have :=p.cap x px top
      obtain ⟨y,yl,yu,q,d⟩:=popOther (by omega:4*a+k+1≤x) (by omega) px p.ev
      obtain ⟨qr,_,sub⟩:=Narrow.upperPair (a:=a) top (by omega) (by omega) yu px q d.symm c
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (Interval.recursion.mp z).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec)
        ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.l,p.u,p.w,p.t0,p.t1,
          fun z h=>(qr _ (by omega)).trans (p.q z h),fun z b=>p.cap _ b.1.1,?_,by
          rw [FifthHigh.extra (by omega),FifthHigh.extra (by omega)];exact p.debt⟩ rfl⟩
      have q:=sub (4*a+k+1) (5*a) (by omega) (by omega) yl yu (by omega)
      have w:=p.ev;unfold ys at w ⊢;unfold duo at q;omega
    by_cases eq:x=4*a
    · subst x
      have zero:ys a k (cut a c P (3*a+(k-1)))=0:=by
        apply pop0;intro z u w v;exact v.2 (by unfold D;omega)
      exact ((p.match s (by omega) (by omega) qk (by rw [zero])).flip
        (by unfold D;omega)).reject ⟨px,z⟩
    by_cases b:ys a k (cut a c P x)%2=0
    · exact (p.match s (by omega) (by omega) px b).reject ⟨px,z⟩
    exact p.rise s (by omega) (by omega) px (by omega) ⟨px,z⟩

#print axioms Flood.loss
end High
end
end Screen.DuoPass.Film
