import CoastPassHDry
import CoastPassHChannelPlay
import FanFifthEndRow
import ForkDryFan
import WetEnd
import CrestPassForkAdjacent
namespace Screen.DuoPass.Film.High
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k m n i j r x y z t b u v : Nat} {P Q W R G : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {d g : Nat} {B : Board}

variable {h:Nat}
open FifthHigh.Fork
structure Sounding (a c k m i:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  q:∀ z,z≤a→(P (3*a+z) ↔ z≠k+m)
  lo:2≤i
  hi:i≤m-4
  e:i%2=0
  head:∀ z,1≤z→z<i→P (4*a+z)
  gap:¬P (4*a+i)
  full:∀ z,2≤z→z≤i+1→P (4*a+k+z)
  cap:∀ z,P z→z<4*a+k+m
  left:pop P (4*a+1) (4*a+k+2)%2=1
  right:pop P (4*a+k+2) (4*a+k+m)%2=1
  sep:∀ j,3≤j→j≤m-3→pop P (4*a+1) (4*a+j)%2=1 ∨ pop P (4*a+k+j+1) (4*a+k+m)%2=1

variable (s:Bounds a c k m) (p:Sounding a c k m i P)
include s p

theorem Sounding.one
    (g : P x) (l : 4*a+k+2≤x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.cap _ g
  let R:=Interval.duo a c P (3*a+1) x
  let W:Board:=fun z=>P z ∧ z≠x ∧ 4*a+k+2≤z
  have u : inside (4*a+k+2) (5*a-1) W := by
    intro z w;have :=p.cap _ w.1;exact ⟨w.2.2,by omega⟩
  have d : pop W (4*a+k+2) (5*a-1)%2=0 := by
    have e:=p.right
    rw [show 4*a+k+m=5*a-1 by omega] at e
    have a₂:=popDrop (P:=P) (Q:=W) l (by omega : x<5*a-1) g (by intro z b t;unfold W;rw [and_iff_left b])
    omega
  have eq : R=augment (EdgeFifth.foot a c) W := by
    funext z;apply propext
    by_cases b:z≤4*a
    · have lo : P z ↔ Physical.Board a c z ∧ z≠4*a-1 := by
        by_cases t:3*a≤z
        · obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le t
          rw [p.q _ (by omega),and_iff_right (EdgeFifth.footPhys s (by omega))];omega
        refine ⟨fun v=>⟨p.f.ok.1 _ v,by omega⟩,fun v=>?_⟩
        have z₁:=v.1.1;have z₂:=v.1.2
        rw [←Physical.monoid (by omega : c<a),Interval.member s.region] at z₂
        by_cases e:2*a≤z
        · exact p.f.haveAt _ e (by omega)
        exact p.f.gen _ (by omega) (by omega)
      unfold R Interval.duo cut augment EdgeFifth.foot W
      rw [and_iff_left (by unfold D;omega : ¬D a c x z),
        show ¬D a c (3*a+1) z ↔ z≠3*a+1 by unfold D;omega,lo,
        or_iff_left (by intro u;have :=u.2.2;omega)]
      exact ⟨fun r=>⟨r.1.1,b,r.2,r.1.2⟩,fun r=>⟨⟨r.1,r.2.2.2⟩,r.2.2.1⟩⟩
    unfold augment EdgeFifth.foot
    rw [or_iff_right (by intro u;exact b u.2.1)]
    exact ⟨fun h=>by
      have :=h.1.2;unfold D at this;exact ⟨h.1.1,fun e=>h.2 (.inl e.symm),by omega⟩,
      fun h=>by have :=u _ h;exact ⟨⟨h.1,by unfold D;omega⟩,by have :=h.2.1;unfold D;omega⟩⟩
  refine ⟨(p.q 1 (by omega)).mpr (by omega),⟨g,by unfold D;omega⟩,?_⟩
  change Loss a c off R;rw [eq];exact EdgeFifth.fullLast s u d


theorem Sounding.rotate (x:Nat) (px:P x) (l:4*a+2≤x) (u:x<4*a+k+2) :
    ∃ y i,cut a c P x y ∧ Sounding a c k m i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=p.lo;have :=p.hi;have :=p.e
  have tip:=p.head 1 (by omega) (by omega)
  have skip (j:Nat) (d:4*a+2≤j) : pop P (4*a+1) j=1+pop P (4*a+2) j := by
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) d,
      popSingle (by omega) (by omega) tip (by intro z l u _;omega)]
  have even:pop P (4*a+2) (4*a+k+2)%2=0:=by
    have o:=p.left;rw [skip _ (by omega)] at o;omega
  obtain ⟨y,r,w,py,b,adj⟩:=neighbor px l u even
  obtain ⟨q,t,drop⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) px py b c
  let R:=duo a c P x y
  let z:=min i (min (x-4*a) (y-4*a))
  have zz:z=i ∨ 4*a+z=x ∨ 4*a+z=y:=by unfold z;omega
  have h:2≤z ∧ z≤i ∧ 4*a+z≤x ∧ 4*a+z≤y:=by unfold z;omega
  have ev:z%2=0:=by
    by_cases o:z%2=0
    · exact o
    have odd:pop P (4*a+2) (4*a+z+1)%2=0:=by
      rw [popfull]
      · omega
      intro j d v;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤j)
      exact p.head _ (by omega) (by omega)
    have :=adj _ (by omega) (by omega) odd
    omega
  refine ⟨y,z,⟨py,by unfold D;omega⟩,CrestPass.kept s.toSize p.f (by omega) (by omega),
    fun z l=>(q _ (by omega)).trans (p.q z l),h.1,by omega,ev,?_,?_,?_,
    fun z h=>p.cap _ h.1.1,?_,?_,?_⟩
  · intro j l v;exact (t _ (by omega)).mpr ⟨p.head j l (by omega),by omega⟩
  · intro a₀;have d:=(t _ (by omega:4*a+z<5*a)).mp a₀
    exact p.gap (by rw [←show z=i by omega];exact d.1)
  · intro j d v;exact (t _ (by omega)).mpr ⟨p.full _ d (by omega),by omega⟩
  · have d:=drop (4*a+1) (4*a+k+2) (by omega) u (by omega) w (by omega)
    have :=p.left;omega
  · rw [popEq (Q:=P) (by intro z l u;rw [t _ (by omega),and_iff_left (by omega)])];exact p.right
  intro j d v
  rcases p.sep j d v with left|right
  · left
    have E:=adj (4*a+j) (by omega) (by omega) (by rw [skip _ (by omega)] at left;omega)
    by_cases e:x<4*a+j
    · have :=drop (4*a+1) (4*a+j) (by omega) e (by omega) (E.mp e) (by omega);omega
    rw [popEq (Q:=P) (by intro z l u;rw [t _ (by omega),and_iff_left (by omega)])];exact left
  right;rw [popEq (Q:=P) (by intro z l u;rw [t _ (by omega),and_iff_left (by omega)])];exact right

#print axioms Sounding.one
#print axioms Sounding.rotate
end
end Screen.DuoPass.Film.High
