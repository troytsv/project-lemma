import CrestPassForkMoreSafe
import GapPassFilmMismatch
import CoastPassHRillLaw
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}
variable {h:Nat}
open Dawn

structure Inlet (a c k m g:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  l:2≤g
  u:g≤m
  q0:P (3*a)
  q1:P (3*a+1)
  mid:∀ z,m<z→z≤k→P (3*a+z)
  hm:¬P (3*a+(k+m))
  gap:¬P (3*a+g)
  tip:P (4*a+1)
  cap:∀ z,P z→4*a<z→z<4*a+g ∨ 4*a+k+g<z ∧ z<4*a+k+m
  d:hs a P%2=1
  e:pop P (4*a+1) (4*a+m+1)%2=1
  o:ys a k P%2=1

variable (s:Bounds a c k m) (p:Inlet a c k m g P)
include s p

theorem Inlet.air (x:Nat) (l:2≤x) (u:x≤a) (w:P (3*a+x))
    (ev:ys a k (cut a c P (3*a+x))%2=0) : Answer a c P (3*a+x) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u
  have b:g<x:=by
    apply Nat.lt_of_not_ge;intro t
    have eq:ys a k (cut a c P (3*a+x))=ys a k P:=by
      apply popEq;intro z l u;apply and_iff_left_of_imp;intro q
      have :=p.cap _ q (by omega);unfold D;omega
    have :=p.o;omega
  let R:=duo a c P (3*a+x) (4*a+1)
  have q (z) (h:z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠x := by
    unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  have f:=CrestPass.kept s.toSize p.f (x:=3*a+x) (y:=4*a+1) (by omega) (by omega)
  have z:R (3*a):=⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have one:=(q 1 (by omega)).mpr ⟨p.q1,by omega⟩
  have e:pop R (4*a+2) (4*a+m+1)%2=0:=by
    have o:=p.e
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popSingle (by omega) (by omega) p.tip (by intro j l u p;omega)] at o
    rw [popEq (Q:=P) (by intro z v d;unfold R;rw [duo_eq]
                         apply and_iff_left_of_imp;intro w;have :=p.cap _ w (by omega);unfold Gone D;omega)]
    omega
  have d:hs a R%2=0:=by
    unfold hs R duo;rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+x))) (by
      intro z l u;apply not_congr;apply and_iff_left;unfold D;omega),←toggle (by omega) (by omega) w c]
    have h:=p.d;unfold hs at h;omega
  refine ⟨w,⟨p.tip,by unfold D;omega⟩,?_⟩
  by_cases mid:m<x ∧ x≤k
  · refine xEven (P:=R) s f z one ?_ e d (maxTwo (i:=x) (j:=x) ?_)
    · intro y b;by_cases l:4*a<y
      · have :=p.cap _ b.1.1 l;have d:=b.1.2;have r:=b.2;unfold D at d r;omega
      omega
    intro j v b h;rw [CrestPass.hole,q _ (by omega),and_iff_right (p.mid _ v (by omega))] at h;omega
  refine Film.merge (P:=R) s f z one ?_ e ?_ d
    (fun z l u=>(q _ (by omega)).mpr ⟨p.mid _ l u,by omega⟩)
    ⟨g,p.l,p.u,fun t=>p.gap t.1.1⟩ (.inr ?_)
  · intro y r;unfold segment
    by_cases l:4*a<y
    · have :=p.cap _ r.1.1 l;have d:=r.2;unfold D at d;omega
    omega
  · rw [popEq (Q:=cut a c P (3*a+x)) (by intro z l u;unfold R duo;apply and_iff_left;unfold D;omega)]
    exact ev
  intro h;have :=p.cap _ h.1.1 (by omega);omega

theorem Inlet.xOne : Answer a c P (4*a+1) (3*a+k):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u
  refine Answer.flip ?_ (by unfold D;omega)
  apply p.air s k (by omega) (by omega) (p.mid k (by omega) (by omega))
  unfold ys;rw [pop0 (by intro z l u q;exact q.2 (by unfold D;omega))]

theorem Inlet.oddX (x:Nat) (h:g≤x) (u:x≤a) :
    pop (cut a c P (3*a+x)) (4*a+1) (4*a+m+1)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.l;have :=p.u
  rw [popEq (Q:=P)];exact p.e
  intro z l b;apply and_iff_left_of_imp;intro q;have :=p.cap _ q (by omega);unfold D;omega

#print axioms Inlet.air
#print axioms Inlet.xOne
end
end Screen.DuoPass.Film.High
