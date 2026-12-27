import NearLineMiddleAnchorPenTrailPair
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Trail.lowC (s : Size a c) (f : Trail a c l t P)
    (p : P z) (b : 2*a<z) (v : z<2*a+t) :
    ∃ y, 2*a<y ∧ y<2*a+t ∧ P y ∧ y≠z ∧ Trail a c l t (duo a c P z y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  suffices ∃ i, 2*a<i ∧ i+1<2*a+t ∧ (i<2*a+l ∧ i%2=1 ∨ 2*a+l<i ∧ i%2=0) ∧
      P i ∧ P (i+1) ∧ (z=i ∨ z=i+1) by
    obtain ⟨i,h,u,d,q,w,e⟩ := this
    have n := f.pair (x:=i) (y:=i+1) s h (by omega) (by omega) (by omega) (by omega)
    rcases e with rfl|rfl
    · exact ⟨_,by omega,u,w,by omega,n⟩
    exact ⟨i,h,by omega,q,by omega,by rw [swapped];exact n⟩
  by_cases g : z<2*a+l
  · obtain ⟨i,h,u,n,q,w,e⟩ := f.pre.mate p (by omega) g (by omega)
    exact ⟨_,h,by omega,.inl ⟨by omega,by omega⟩,q,w,e⟩
  have d : z≠2*a+l := fun h => f.gap (h ▸ p)
  obtain ⟨i,h,u,n,q,w,e⟩ := f.post.mate p (by omega) v (by omega)
  exact ⟨_,by omega,u,.inr ⟨by omega,by omega⟩,q,w,e⟩

theorem Regular.cMove (s : Size a c) (f : Regular a c l t P)
    (p : P z) (d : 2*a<z) : Answer a c (UnitTrail a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have b : z<2*a+k a c+t := by
    have := f.bound z p;have y : z≠2*a+k a c+t := fun h => f.empty (h ▸ p);omega
  by_cases e : z<2*a+t
  · obtain ⟨y,b',v,q,n,t'⟩ := f.toTrail.lowC s p d e
    refine .inr ⟨_,survives q n (by omega),.inl ⟨l,t,t',fun p => f.empty p.1.1,
      ?_,?_,fun g p => f.start g p.1.1⟩⟩
    · change pop (duo a c P z y) _ _%2=0
      rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
      exact f.tail
    intro j h
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.guard j.1.1 h.1.1)
  obtain ⟨y,b',v,q,n,_,g⟩ := safeMate (u:=2*a+k a c+t-2) (v:=2*a+k a c+t-1)
    s (by omega) (by omega) (by omega) (by omega) (by omega) f.tail p (by omega) b
  refine .inr ⟨_,survives q n (by omega),.inl ⟨l,t,
    f.toTrail.pair s d (by omega) (by omega) (by omega) (.inr (.inr ⟨by omega,b'⟩)),
    fun p => f.empty p.1.1,?_,fun j h => g h.1.1 (f.guard j.1.1 h.1.1) h,
    fun d p => f.start d p.1.1⟩⟩
  have n' := duoCount (a:=a) p q n.symm (by omega : 2*a+t≤z) b b' v (by omega) c
  have := f.tail
  change pop (duo a c P z y) _ _%2=0
  omega

end
end NearPass.Anchor.Pen
