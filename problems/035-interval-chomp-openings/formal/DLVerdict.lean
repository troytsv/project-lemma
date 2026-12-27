import DLShort
namespace Current.Delta
open Interval Fan
noncomputable section
variable {a c p i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

theorem Narrow.legal (s : Narrow a p P) : Legal a p (canonical a p P) := by
  have lo := s.lo; have w := s.wide
  have hp := s.even
  refine ⟨lo,w,fun z=>(s.has z).2.2,?_,?_⟩
  · intro x y u t d
    by_cases h : x=y
    · exact h.symm ▸ t
    have m := (s.has y).2.2 t
    have j : P y := by
      unfold ground at u m
      unfold canonical top at t
      unfold D at d
      rcases t with t|t|t
      · omega
      · omega
      exact t.2
    have g : strip a p x := by unfold ground at u;unfold strip;unfold top at hp;omega
    have l := s.closed _ _ g j d
    by_cases k : x=p
    · have full : pop P p (upper a p)=upper a p-p := by
        apply popfull
        intro z f b
        refine s.closed z y (.inl b) j ?_
        unfold ground at m
        unfold D at d ⊢
        unfold upper at b
        omega
      exact .inr (.inl ⟨k,by rw [full,hp.1]⟩)
    unfold canonical top
    unfold ground at u
    unfold top upper at hp;unfold upper;grind only
  intro i b t
  obtain ⟨j,h,f⟩ := s.hole
  exact ⟨j,h,by unfold canonical;grind only⟩

theorem Narrow.judge (s : Narrow a p P) (size : p=4+2*n) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) P ↔ accepts (word a p n) 3 (canonical a p P) := by
  have := s.even;have := s.wide
  rw [s.fillLoss,Fan.judge size s.legal]
  apply s.squeeze.eq (n:=2*a+p)
  · intro z v;have h := (s.has z).2.1 v;unfold strip at h;omega
  intro z v;have h := (s.has z).2.2 v;unfold ground at h;omega
#print axioms Narrow.judge
end
end Current.Delta

