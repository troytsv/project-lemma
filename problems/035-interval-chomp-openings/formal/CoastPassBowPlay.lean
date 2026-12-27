import CoastPassBowMoves
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
open Wing
variable {M:Prop}

theorem raisedBow (s:Bounds a c k n) (l:a-2≤x) (u:x<a) :
    Bow a c k n (x-k) True (raised a c n x) :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  refine ⟨(heavy s l).floor,by omega,?_,?_,?_,?_⟩
  · intro z l u;unfold raised back
    rw [and_iff_right (prepared s z (by omega))];omega
  · intro z l u;right;exact ⟨by omega,by omega,.inl (by omega)⟩
  · rintro z (⟨w,_⟩|⟨b,d,t⟩) <;> rw [and_iff_left trivial] <;> omega
  intro _;right;exact ⟨by omega,by omega,.inr (by omega)⟩

theorem clearBow (s:Bounds a c k n) (l:a-2≤x) (u:x<a) :
    Bow a c k n (x-k) False (clear a c n x) :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have g:=raisedBow s l u
  refine ⟨(clearDock s l).floor,g.idx,?_,?_,?_,by intro h;contradiction⟩
  · intro z l u;unfold Wing.clear cut D;rw [g.top z l u];omega
  · intro z l u;exact ⟨g.head z l u,by unfold D;omega⟩
  intro z p;have :=g.bound _ p.1;have :=p.2;unfold D at this;omega

theorem calm (s:Bounds a c k n) (l:a-2≤x) (u:x<a)
    (v : inside (5*a+(k+2)) (6*a-2) W) (e : pop W (5*a+(k+2)) (6*a-2)%2=0) :
    Loss a c off (augment (clear a c n x) W) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  refine carry (clearDock s l).cap (by omega) v e ?_ (by omega)
  intro V h z b r
  by_cases h₀ : b=other a x
  · subst b
    obtain ⟨p,q⟩:=lastPlay s l u h
    have t:=standard s (finalDock s l u) (Wing.third s x l u) (finalRule s l u) (by omega) h z
    intro w
    exact (recursion.mp w).2 ⟨_,p,by change Loss a c off (duo _ _ _ _ _);rwa [q]⟩
  refine (clearBow s l u).turns s V h (by omega) r (fun t=>r.2 (.inl t.symm)) ?_
  intro p b'
  have :=((clearBow s l u).top b (by omega) (by omega)).mp r
  unfold other at h₀;omega

theorem pulse (s:Bounds a c k n) (l:a-2≤x) (u:x<a)
    (v:inside (5*a+(k+2)) (5*a+x) W)
    (e:pop W (5*a+(k+2)) (5*a+x)%2=1) :
    Loss a c off (augment (raised a c n x) W) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have q:=raisedBow s l u
  have b:¬Loss a c off (raised a c n x):=by
    have t:=calm s l u (W:=DuoPass.nil) (by intro _ h;contradiction)
      (by rw [pop0 (by intro _ _ _ m;contradiction)])
    have z : augment (clear a c n x) DuoPass.nil=clear a c n x := by
      funext;unfold augment DuoPass.nil;simp
    rw [z] at t
    exact fun g=>(recursion.mp g).2 ⟨_,q.last trivial,t⟩
  refine carry (heavy s l).cap (by omega) v e ?_ (fun _=>b)
  intro V h z b r
  by_cases h₀ : b=5*a+(n-1)
  · subst b
    obtain ⟨y,T,p,t,a₀,b₀⟩:=dropLast s l u h z
    have a':=calm s l u a₀ b₀
    intro w
    exact (recursion.mp w).2 ⟨_,p,by change Loss a c off (duo _ _ _ _ _);rwa [t]⟩
  exact q.turns s V h (by omega) r h₀ (by intros;trivial)

end Bay
theorem wings (s:Bounds a c k n) : Wings a c k n := by
  constructor
  · intro x l u W w e
    rw [merge]
    exact Wing.standard s (Wing.light s l) (Wing.front s x l u) (Wing.lightRule s l u)
      (by omega) (moveSupport a w) (by rw [moveCount];exact e)
  intro x l u W w e
  rw [merge]
  exact Bay.pulse s l u (moveSupport a w) (by rw [moveCount];exact e)
#print axioms wings
end
end Screen.Coast
