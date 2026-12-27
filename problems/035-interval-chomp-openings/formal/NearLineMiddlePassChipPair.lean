import NearLineMiddlePassChip
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Basis (a c i n : Nat) (P : Board) : Prop extends Scar a c i P where
  st : Stamp a c P n
  low : i=a-4 → ¬P (4*a-5)

theorem Basis.off (f : Basis a c i n P) (g : i=a-4) : P (4*a-5) ↔ false=true :=
  iff_of_false (f.low g) (by decide)

theorem Basis.remove (s : Size a c) (f : Basis a c i n P) (b : Flag)
    (h : cleared n m b) : Basis a c i m (cut a c P (atPoint a c b)) :=
  ⟨f.play s (atBound s b).2.2,f.st.after s b h,fun e p=>f.low e p.1⟩

theorem Basis.twice (s : Size a c) (f : Basis a c i n P) (b d : Flag)
    (h : on n b) (g : on n d) (u : cleared n m b) (v : cleared m j d) (e : b≠d)
    (law : VoidLaw a c i j) : pair a c P (atPoint a c b) (atPoint a c d) := by
  have := s.width;have := s.offset
  have r := atBound s b;have t := atBound s d
  have q := (f.remove s b u).remove s d v
  refine both (f.st.has b h) (f.st.has d g) ?_ (by omega) (by omega)
    (law q.toScar q.st q.low)
  cases b <;> cases d <;> simp_all only [atPoint,ne_eq,not_true_eq_false] <;> omega

theorem Face.retire (s : Size a c) (f : Face a c (a-4) n P)
    (b : Flag) (h : on n b) (u : cleared n m b)
    (law : VoidLaw a c (a-4) m) : pair a c P (atPoint a c b) (4*a-5) := by
  have := s.width;have := s.offset
  have r := atBound s b
  refine both (f.stamp.has b h) (f.tip rfl) (by omega) (by omega) (by omega)
    (law (P:=duo a c P (atPoint a c b) (4*a-5)) ?_ ?_ (fun _ p=>p.2 (.inl rfl)))
  · have g := f.toScar.play s r.2.2
    refine ⟨⟨g.toFrame.keep (by omega),g.lo,g.hi,g.odd,?_,?_,?_⟩,?_,
      fun _ p=>g.roof _ p.1,fun _ p=>g.start _ p.1⟩
    · exact fun _ j t=>survives (g.fullB _ j t) (by omega) (by omega)
    · exact fun _ j t=>⟨fun p=>(g.fullC _ j t).mp p.1,
        fun h=>survives ((g.fullC _ j t).mpr h) (by omega) (by omega)⟩
    · exact fun _ j t y=>survives (g.fullD _ j t y) (by omega) (by omega)
    exact fun _ j t=>survives (g.lowD _ j t) (by omega) (by omega)
  exact (f.stamp.after s b u).preserves (fun _ _ _ _=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩)

theorem double0 (s : Size a c) (law : Hinge.GuardedLaw a c) : VoidLaw a c i 0 := by
  intro P f st d
  by_cases e : i=a-4
  · subst i;exact voidZero s law f st d
  have := s.odd;have := s.width;have := s.offset;have := f.hi;have := f.odd
  exact plain s (pen s) (i:=i) (by omega)
    ⟨f,by omega,st,by rw [f.flat s (st.not .p rfl)]⟩

theorem Blank.present (s : Size a c) (l : i≤a-6) (law : VoidLaw a c i n) : Law a c i n := by
  intro P f
  have := s.width;have := s.offset
  exact law f.toScar f.stamp (by omega)

theorem exactEnds (s : Size a c)
    (z : Quiet a c P (3*a-3)) (y : Quiet a c P (3*a-2))
    (w : Quiet a c P (3*a-1)) (d : Quiet a c P (3*a)) :
    ∀ x, 3*a-3≤x → x≤3*a → Quiet a c P x := by
  have := s.width;have := s.offset
  intro x j t
  rcases (show x=3*a-3 ∨ x=3*a-2 ∨ x=3*a-1 ∨ x=3*a by omega) with rfl|rfl|rfl|rfl
  · exact z
  · exact y
  · exact w
  exact d


end
end NearPass.Index
