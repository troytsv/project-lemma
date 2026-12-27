import NearLineMiddleProtectedSpinePreserve
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem mirror (s : Size a c) (u : Long a c P) (l : 2*a+(c-2)≤x) (p : P x) :
    Answer a c (Long a c) (cut a c P x) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have := u.roof _ p
  by_cases d : x<2*a+2*(c-1)
  · obtain ⟨y,m,n,t,q,r,pos⟩:=u.aligned.mate p l d (by omega)
    refine Anchor.again q r (by omega) (by omega) (by omega) pos
      (keep s u m (by omega) (u.aligned.drop (i:=y) (by omega) ?_ t) ?_
        (compat s u (.inl ⟨m,by omega,by omega,n⟩)) ?_ (u.strip.byEq (by omega) ?_))
    · intro z l h;exact duoBefore (by omega) (by omega)
    · rw [popEq (Q:=P) (by intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega))]
      exact u.even
    · rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega),u.last]
    intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  by_cases t : x<3*a-3
  · obtain ⟨y,m,n,q,e,g⟩:=pack s u (by omega) t p
    have v := duoCount (a:=a) p q (by omega) (by omega) t m n (by omega) c
    refine Anchor.again p q (by omega) (by omega) (by omega) (.inl rfl)
      (keep s u l (by omega) (u.aligned.byEq (by omega) ?_) (by have := u.even;omega) g ?_
        (u.strip.byEq (by omega) ?_))
    · intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
    · rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega),u.last]
    intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  by_cases top : 3*a≤x
  · obtain ⟨y,m,n,t,q,r,pos⟩:=u.strip.mate p top (by omega) (by omega)
    refine Anchor.again q r (by omega) (by omega) (by omega) pos
      (keep s u (by omega) (by omega) (u.aligned.byEq (by omega) ?_) ?_
        (compat s u (.inr ⟨by omega,by omega⟩)) ?_ (u.strip.drop (i:=y) (by omega) ?_ t))
    · intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
    · rw [popEq (Q:=P) (by intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega))]
      exact u.even
    · rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega),u.last]
    intro z l h;exact duoBefore (by omega) (by omega)
  have ne : x≠3*a-3 := fun e=>u.noJ (e ▸ p)
  have pos : x=3*a-2 ∨ x=3*a-1 := by omega
  have q : P (3*a-2) := pos.elim (fun e=>e ▸ p) (fun e=>u.last.mpr (e ▸ p))
  refine Anchor.again q (u.last.mp q) (by omega) (by omega) (by omega) pos
    (keep s u (by omega) (by omega) (u.aligned.byEq (by omega) ?_) ?_
      (compat s u (.inr ⟨by omega,by omega⟩))
      (iff_of_false (fun t=>t.1.2 (.inl rfl)) (fun t=>t.2 (.inl rfl))) (u.strip.byEq (by omega) ?_))
  · intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · rw [popEq (Q:=P) (by intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact u.even
  intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)

#print axioms mirror
end
end NearPass.SpineBand
