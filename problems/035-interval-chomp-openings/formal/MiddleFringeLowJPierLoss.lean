import MiddleFringeLowJPier

namespace Screen.Coast.LowJ
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo


open FifthHigh
theorem Pier.north (s : Bounds a c k m) (g : Pier a c k m i j P)
    (_p : P x) (b : x<3*a) (q : cut a c P x y) (d : 4*a<y) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have par:=g.par
  obtain ⟨l,u⟩:=g.cap _ q.1 d
  have h:=q.2;unfold D at h
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a≤x)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤z)
  by_cases e:t=m
  · subst t
    obtain ⟨rfl,rfl⟩:=par
    exact (LowJ.north s g.f g.q).reject
  have q0 : P (3*a) := (g.q 0 (by omega)).mpr (by omega)
  have q1 : ¬P (3*a+1) := by rw [g.q _ (by omega)];omega
  let a' := pop P (3*a+2) (3*a+(m-3)+1)
  refine (northN s g.f q0 q1 (by omega : 4≤t) (by omega) ((g.q _ (by omega)).mpr (by omega))
    (fun z l h=>(g.q _ (by omega)).mpr (by omega)) (decide (a'%2=1)) ?_).reject
  change a'%2=_
  by_cases t:a'%2=1 <;> simp [t] <;> omega

theorem Pier.loss (s : Bounds a c k m) (g : Pier a c k m i j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases b : 4*a<x
    · obtain ⟨l,u⟩:=g.cap x p b
      obtain ⟨y,j',z,q,d⟩:=popOther (by omega : 4*a+k+1≤x) (by omega) p g.ev
      obtain ⟨e,_,w⟩:=Narrow.upperPair b (by omega) (by omega) z p q d.symm c
      let R:=Interval.duo a c P x y
      have dec := size_down (Q:=R) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine (recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec) ?_ rfl⟩
      refine ⟨CrestPass.kept s.toSize g.f (by omega) (by omega),g.par,
        fun z l=>(e _ (by omega)).trans (g.q _ l),fun z p h=>g.cap _ p.1.1 h,?_⟩
      have w₀:=w (4*a+k+1) (5*a) (by omega) (by omega) j' z (by omega)
      have e:=g.ev;unfold ys at e ⊢;unfold Interval.duo at w₀;omega
    by_cases surv : ∃ z,4*a<z ∧ cut a c P x z
    case neg =>
      have t : Plain a c k m 0 i j (GapPass.short a P) := by
        refine ⟨GapPass.shorten g.f,fun z h=>h.2,g.par, .inl rfl,?_⟩
        intro z u;unfold GapPass.short;rw [g.q _ u];omega
      have e : cut a c (GapPass.short a P) x=cut a c P x := by
        funext z;apply propext
        exact ⟨fun p=>⟨p.1.1,p.2⟩,fun q=>⟨⟨q.1,Nat.le_of_not_gt fun h=>surv ⟨z,h,q⟩⟩,q.2⟩⟩
      exact (recursion.mp (t.loss s)).2 ⟨x,⟨p,by omega⟩,by rwa [e]⟩
    obtain ⟨z,w,q⟩:=surv
    by_cases u:x<3*a
    · exact g.north s p u q w ⟨p,r⟩
    by_cases e:x=3*a
    · subst x
      have f : Room a c (3*a+1) P := by
        refine ⟨g.f.toReady,?_⟩
        intro y l u;by_cases v:y<3*a
        · exact g.f.haveAt _ l v
        rw [show y=3*a by omega];exact p
      exact (CoastPass.zero s.toSize s.e f (by omega)).reject ⟨p,r⟩
    by_cases a:x=4*a
    · subst x;exact (g.top s).reject ⟨p,r⟩
    exact g.high s p (by omega) (by omega) q w ⟨p,r⟩
#print axioms Pier.loss

end
end Screen.Coast.LowJ
