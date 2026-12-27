import NearLineMiddleProtectedHolesSplit
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem restoreC (s : Size a c) (u : Shape a c d P) (l : 2*a+2≤x) (v : 2*a+2≤y)
    (first : pairs (duo a c P x y) (2*a+2) (2*a+2*(c-1)))
    (mid : pop (duo a c P x y) (2*a+2*(c-1)) (2*a+k a c+d)%2=0)
    (head : duo a c P x y (2*a+k a c+d) ↔ duo a c P x y (2*a+k a c+2))
    (tail : pairs (duo a c P x y) (2*a+k a c+3) (3*a)) :
    Shape a c d (duo a c P x y) := by
  have := s.width;have := s.offset;have := s.even
  have same : ∀ z, z<2*a+2 → (duo a c P x y z ↔ P z) :=
    fun z h=>duoSame (by omega) (by omega) (by omega) (by omega)
  exact ⟨duoFrame u.toFrame (by omega) (by omega),u.mode,fun _ p=>u.bound _ p.1.1,
    (same _ (by omega)).mpr u.b0,(same _ (by omega)).mpr u.b1,
    u.low.byEq (by omega) (fun _ _ _=>same _ (by omega)),
    fun z l h=>(same _ (by omega)).mpr (u.high z l h),(same _ (by omega)).mpr u.c0,
    fun p=>u.c1 p.1.1,first,mid,head,fun e p=>u.skip e p.1.1,
    fun e p=>(same _ (by omega)).mpr (u.guard e p.1.1),tail⟩

theorem pairC (s : Size a c) (u : Shape a c d P) (l : 2*a+2≤x) (p : P x) :
    Answer a c (Shape a c d) (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.mode
  have eq : k a c=a+1-c := rfl
  have := u.bound x p
  by_cases first : x<2*a+2*(c-1)
  · obtain ⟨z,m,n,t,q,r,pos⟩ := u.first.mate p l first (by omega)
    refine Anchor.again q r (by omega) (by omega) (by omega) pos
      (restoreC s u m (by omega) (u.first.drop (i:=z) (by omega) ?_ t) ?_ ?_
      (u.tail.byEq (by omega) ?_))
    · intro y l h;exact duoBefore (by omega) (by omega)
    · rw [popEq (Q:=P) (by intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega))]
      exact u.mid
    · rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega),u.head]
    intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  by_cases mid : x<2*a+k a c+d
  · obtain ⟨y,m,n,q,ne⟩ := popOther (by omega) mid p u.mid
    have := duoCount (a:=a) p q (by omega) (by omega) mid m n (by omega) c
    refine Anchor.again p q (by omega) (by omega) (by omega) (.inl rfl)
      (restoreC s u l (by omega) (u.first.byEq (by omega) ?_) (by have := u.mid;omega) ?_
        (u.tail.byEq (by omega) ?_))
    · intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
    · rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega),u.head]
    intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  by_cases tail : 2*a+k a c+3≤x
  · obtain ⟨z,m,n,t,q,r,pos⟩ := u.tail.mate p tail (by omega) (by omega)
    refine Anchor.again q r (by omega) (by omega) (by omega) pos
      (restoreC s u (by omega) (by omega) (u.first.byEq (by omega) ?_) ?_ ?_
      (u.tail.drop (i:=z) (by omega) ?_ t))
    · intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
    · rw [popEq (Q:=P) (by intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega))]
      exact u.mid
    · rw [duoSame (by omega) (by omega) (by omega) (by omega),
        duoSame (by omega) (by omega) (by omega) (by omega),u.head]
    intro y l h;exact duoBefore (by omega) (by omega)
  have pos : x=2*a+k a c+d ∨ x=2*a+k a c+2 := by
    by_cases e : d=0 ∧ x=2*a+k a c+1
    · exact False.elim (u.skip e.1 (e.2 ▸ p))
    omega
  have q : P (2*a+k a c+d) := pos.elim (fun e=>e ▸ p) (fun e=>u.head.mpr (e ▸ p))
  refine Anchor.again q (u.head.mp q) (by omega) (by omega) (by omega) pos
    (restoreC s u (by omega) (by omega) (u.first.byEq (by omega) ?_) ?_
      (iff_of_false (fun t=>t.1.2 (.inl rfl)) (fun t=>t.2 (.inl rfl))) (u.tail.byEq (by omega) ?_))
  · intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · rw [popEq (Q:=P) (by intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact u.mid
  intro y l h;exact duoSame (by omega) (by omega) (by omega) (by omega)

#print axioms pairC
end
end NearPass.Band.Holes
