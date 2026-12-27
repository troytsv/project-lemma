import NearLineMiddleProtectedHingeLightTail
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded
theorem lightGood (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (pr : ProtectedLaw a c) (u : Light a c r P) : Loss a c off P := by
  have := s.width; have := s.offset
  refine inductionOnBoard (Pocket a c) ?_ ⟨r,u⟩
  rintro Q ⟨b,w⟩
  refine ⟨fun z t => by have := w.bound _ t; unfold k at *; omega,
    lowQuiet s ll hl w.toFrame (w.low 0 (by omega)) (fun _ => w.prev) (w.nu),?_⟩
  intro x l p
  have v := w.bound _ p
  by_cases j : 2*a≤x
  · by_cases e : 2*a+(c-2)≤x
    · exact w.pairC s e p
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le j
    by_cases h : i=0
    · subst i
      have q : Q (a+(a-1)) := by rw [show a+(a-1)=2*a-1 by omega];exact w.last
      have n : T a (cut a c Q (a+(a-1))) a=T a Q a := by
        apply popEq; intro z l r; exact ⟨And.left,fun p => survives p (by omega)
          (by have := w.bound _ p; unfold k at *; omega)⟩
      refine .inl (done (survives q (by omega) (by omega)) ?_)
      change Loss a c off (duo a c Q (2*a) (a+(a-1)))
      rw [swapped]
      exact w.toNear s hh (by omega) (by omega) q (by rw [n,w.cTotal s])
    exact w.afterC s (by omega) (by omega) p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  by_cases b' : i<c-2
  · exact .inl (w.lowB s pr b' p)
  by_cases t : T a (cut a c Q (a+i)) a%2=1
  · exact .inl (done (survives (w.before 0 w.pos) (by omega) (by omega))
      (w.toNear s hh (by omega) (by omega) p t))
  exact w.split s (by omega) (by omega) p t

#print axioms lightGood


theorem PlainW.light (s : Size a c) (u : PlainW a c r P) : Light a c r P := by
  have := u.top;have := u.odd;have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  exact ⟨u.toFrame,u.pos,u.top,u.odd,u.cols,u.gap,u.row,u.last,u.prev,u.nb,
    prefixC u.odd u.cols u.gap u.cp (by omega) (by omega) (by omega),
    prefixB s u.odd u.top u.row u.bp,u.cp.sub (by omega) (by omega) (by omega),u.roof⟩

theorem plainLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) : PlainLaw a c := by
  intro P r u
  have hh:=hallLaw s ll hl
  exact lightGood s ll hl hh (protectedLaw s ll hl hh) (u.light s)

#print axioms plainLaw
end
end NearPass.Hinge
