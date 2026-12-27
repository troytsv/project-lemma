import CoastPassParity
import FanFifthTrioN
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

theorem Nest.zero (s : Bounds a c k m) (g : Nest a c k m P) : Answer a c P (3*a) (a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  let R:=cut a c P (3*a)
  have d (z) (l : 2*a≤z) (u : z<3*a-2) : R z :=
    ⟨g.f.haveAt _ l u,by unfold D;omega⟩
  have u (z) (l : 3*a-2≤z) (v : z<3*a) : ¬R z := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    intro h;have :=(g.t.d _ (by omega)).mp h.1;omega
  have z : ¬R (3*a) := fun p=>p.2 (.inl rfl)
  refine ⟨(g.t.q 0 (by omega)).mpr (by omega),Relay.generator s.toSize
    (g.f.toReady.keep s.toSize (by omega)) (d:=false) (e:=false) ?_ ?_ ?_ (by rw [bit0 z];decide)⟩
  · intro y l _ _ b
    have w : y=2*a := Nat.le_antisymm (Nat.le_of_not_gt fun t=>
      b _ (Nat.le_refl _) t (d _ (by omega) (by omega))) l
    simp;omega
  · intro y _ h p b
    have w : y<3*a-2 :=Nat.lt_of_not_ge fun t=>u _ t h p
    have e : y+1=3*a-2 := Nat.le_antisymm w (Nat.le_of_not_gt fun t=>
      b (y+1) (by omega) (by omega) (d _ (by omega) t))
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [Rim.popAdd _ (j:=3*a-2) (by omega) (by omega),popfull (fun i l h=>d _ (by omega) h),
      pop0 (by intro i l h p;exact u _ l h p)];omega
  · rw [popfull (fun i l h => d _ (by omega) (by omega))];simp
  rw [pop0 (by intro i l h p;omega)];rfl

theorem Nest.vOne (s : Bounds a c k m) (g : Nest a c k m P) (v : Safe a k m x)
    (w : x≠5*a) (p : P x) : Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let y:=3*a+(m+1)
  let R:=Interval.duo a c P x y
  have u:=v;unfold Safe at u
  have b : y=3*a+(m+1) := rfl
  have t : Trio a k m x R := by
    refine ⟨v,?_,?_⟩
    · intro z h;unfold R Interval.duo cut D;rw [g.t.d _ h];omega
    intro z h;unfold R Interval.duo cut D;rw [g.t.q _ h];omega
  have cap : ∀ z,R z→z≤4*a := by
    intro z d;apply Nat.le_of_not_gt;intro h
    have :=g.cap _ d.1.1 (by omega)
    exact d.2 (by unfold D;omega)
  exact ⟨p,⟨(g.t.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    t.loss s ((g.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega)) cap⟩
#print axioms Nest.vOne
#print axioms Nest.zero


theorem Nest.loss (s : Bounds a c k m) (g : Nest a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases b : 4*a<x
    · obtain ⟨l,u⟩:=g.cap x p b
      obtain ⟨y,j,z,q,d⟩:=popOther (by omega : 4*a+k+1≤x) (by omega) p g.ev
      obtain ⟨e,_,w⟩:=Narrow.upperPair b (by omega) (by omega) z p q d.symm c
      let R:=Interval.duo a c P x y
      have dec := size_down (Q:=R) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec) ?_ rfl⟩
      exact ⟨⟨(g.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
          fun z a b=>(e _ (by omega)).mpr (g.f.haveAt _ a b)⟩,
        ⟨g.t.safe,fun z l=>(e _ (by omega)).trans (g.t.d _ l),fun z l=>(e _ (by omega)).trans (g.t.q _ l)⟩,
        fun z p h=>g.cap z p.1.1 h,by have w₀:=w (4*a+k+1) (5*a) (by omega) (by omega) j z (by omega)
                                      have :=g.ev;unfold Interval.duo at w₀;omega⟩
    by_cases surv : ∃ z,4*a<z ∧ cut a c P x z
    case neg =>
      let R : Board:=fun z=>P z ∧ z≤4*a
      have t : Trio a k m (5*a) R :=
        ⟨g.t.safe,fun z l=>(and_iff_left (by omega : 2*a+z≤4*a)).trans (g.t.d _ l),
          fun z l=>(and_iff_left (by omega : 3*a+z≤4*a)).trans (g.t.q _ l)⟩
      have rdy : Ready a c R :=
        ⟨⟨fun _ p=>g.f.ok.1 _ p.1,fun y p x d u w=>⟨g.f.ok.2 y p.1 x d u w,by have :=p.2;omega⟩⟩,
         fun _ l u=>⟨g.f.gen _ l u,by omega⟩⟩
      have e : cut a c R x=cut a c P x := by
        funext z;apply propext
        exact ⟨fun p=>⟨p.1.1,p.2⟩,fun q=>⟨⟨q.1,Nat.le_of_not_gt fun h=>surv ⟨z,h,q⟩⟩,q.2⟩⟩
      exact (recursion.mp (t.loss s rdy (fun z p=>p.2))).2 ⟨x,⟨p,by omega⟩,by rwa [e]⟩
    obtain ⟨z,w,q,d⟩:=surv
    have :=g.cap _ q w
    unfold D at d
    by_cases e:x=3*a
    · subst x;exact (g.zero s).reject ⟨p,r⟩
    by_cases u:x<2*a+k+(m-2)
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
      exact (g.north s (by omega : 6≤i) (by omega)).reject ⟨p,r⟩
    refine (g.vOne s ?_ (by omega) p).reject ⟨p,r⟩
    unfold Safe
    by_cases l:x<3*a
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
      have :=(g.t.d _ (by omega)).mp p;omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    have :=(g.t.q _ (by omega)).mp p;omega
#print axioms Nest.loss
end
end Screen.DuoPass.FanFifth
