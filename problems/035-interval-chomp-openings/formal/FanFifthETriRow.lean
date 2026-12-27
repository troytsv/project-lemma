import ZeroPassShearGap
import CrestPassForkStand
import EdgeFifthLastQ
import DuoPassYComplete
import FanFifthEndArcLoss
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

structure Tri (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ z,z≤a → (P (3*a+z) ↔ z≠k+m)
  tip : P (4*a+1)
  two : ¬P (4*a+2)
  twin : ∀ z,3≤z→z<m-3→z%2=1→(P (4*a+z) ↔ P (4*a+(z+1)))
  xpos : ∀ z,4*a+3≤z → z<4*a+(m-2) → P z
  cap : ∀ z,4*a+k+2≤z → (P z ↔ z<4*a+k+m ∧ z≠4*a+k+3)

theorem Tri.one (s : Bounds a c k m) (p : Tri a c k m P)
    (g : P x) (l : 4*a+k+2≤x) : Answer a c P (3*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=(p.cap _ l).mp g
  let R:=Interval.duo a c P (3*a+1) x
  let W:Board:=fun z=>P z ∧ z≠x ∧ 4*a+k+2≤z
  have u : inside (4*a+k+2) (5*a-1) W := by
    intro z w;have :=(p.cap _ w.2.2).mp w.1;exact ⟨w.2.2,by omega⟩
  have d : pop W (4*a+k+2) (5*a-1)%2=0 := by
    have a₁:=popDrop (P:=fun _=>True) (Q:=P) (by omega : 4*a+k+2≤4*a+k+3)
      (by omega : 4*a+k+3<5*a-1) trivial (by intro z b t;rw [p.cap _ b,true_and];omega)
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at a₁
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

theorem Tri.twoX (s : Bounds a c k m) (p : Tri a c k m P) :
    Answer a c P (3*a+2) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=Interval.duo a c P (3*a+2) (4*a+1)
  refine ⟨(p.q 2 (by omega)).mpr (by omega),⟨p.tip,by unfold D;omega⟩,Y.single s (P:=R)
    (kept s.toSize p.f (by omega) (by omega)) ?_ ?_ (by omega : 3≤k+m) (by omega) ?_⟩
  · intro z q;by_cases u:z≤4*a
    · exact .inl u
    have t:=q.1.2;have b:=q.2;unfold D at t b
    have :=(p.cap z (by omega)).mp q.1.1;omega
  · have pop₁:=pairPop (P:=R) (i:=4*a+k+3) (j:=4*a+k+m) (l:=4*a+k+3) (u:=5*a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by
        intro z l u;unfold R Interval.duo cut D;rw [p.cap _ (by omega)];omega)
    omega
  intro z l;unfold R Interval.duo cut D;rw [p.q _ l];omega
#print axioms Tri.one
#print axioms Tri.twoX
end
end Screen.DuoPass.FanFifth

