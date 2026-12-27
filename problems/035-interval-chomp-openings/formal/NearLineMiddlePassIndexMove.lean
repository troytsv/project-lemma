import NearLineMiddlePassIndexSolve
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def VoidLaw (a c i n : Nat) := ∀ {P}, Scar a c i P → Stamp a c P n →
  (i=a-4 → ¬P (4*a-5)) → Loss a c off P

theorem Face.single (s : Size a c) (f : Face a c i n P) (b : Flag) (u : cleared n m b)
    (w : E a (cut a c P (atPoint a c b))%2=0) : Face a c i m (cut a c P (atPoint a c b)) :=
  let g := Live.play s ⟨f.toScar,f.tip⟩ (atBound s b).2.2
  ⟨g.1,g.2,f.stamp.after s b u,w⟩

theorem Face.same (s : Size a c) (f : Face a c i n P) (b : Flag)
    (h : on n .o=false) (l : atPoint a c b≤3*a) :
    E a (cut a c P (atPoint a c b))%2=0 := by
  rw [f.toScar.same s (f.stamp.not .o h) (atBound s b).1 l (Nat.le_refl _)]
  exact f.even

theorem Face.double (s : Size a c) (f : Face a c i n P)
    (b d : Flag) (h : on n b) (g : on n d)
    (u : cleared n m b) (v : cleared m j d) (e : b≠d)
    (w : E a (duo a c P (atPoint a c b) (atPoint a c d))%2=0)
    (law : Law a c i j) : pair a c P (atPoint a c b) (atPoint a c d) := by
  have := s.width;have := s.offset
  have r := atBound s b;have t := atBound s d
  have q := Live.play s (Live.play s (show Live a c i P from ⟨f.toScar,f.tip⟩) r.2.2) t.2.2
  refine both (f.stamp.has b h) (f.stamp.has d g) ?_ (by omega) (by omega)
    (law ⟨q.1,q.2,(f.stamp.after s b u).after s d v,w⟩)
  cases b <;> cases d <;> simp_all only [atPoint,ne_eq,not_true_eq_false] <;> omega

theorem Face.dropP (s : Size a c) (f : Face a c i n P) (b : Flag)
    (h : on n b) (g : on n .p)
    (u : cleared n m b) (v : cleared m j .p) (e : b≠.p)
    (law : Law a c i j) : pair a c P (atPoint a c b) (3*a+(c-2)) := by
  apply f.double s b .p h g u v e _ law
  have t := (f.toScar.play s (atBound s b).2.2).play s (atBound s .p).2.2
  exact (t.flat s (fun p=>p.2 (.inl rfl))).symm ▸ rfl

theorem Face.two (s : Size a c) (f : Face a c i n P)
    (b d : Flag) (h : on n b) (g : on n d)
    (u : cleared n m b) (v : cleared m j d) (e : b≠d)
    (y : on n .o=false) (l : atPoint a c b≤3*a) (r : atPoint a c d≤3*a)
    (law : Law a c i j) : pair a c P (atPoint a c b) (atPoint a c d) := by
  apply f.double s b d h g u v e _ law
  have c₁ := f.toScar.play s (atBound s b).2.2
  have q : ¬cut a c P (atPoint a c b) (3*a) := fun p=>f.stamp.not .o y p.1
  unfold duo
  rw [c₁.same s q (atBound s d).1 r (Nat.le_refl _)]
  exact f.same s b y l

theorem Face.dropTop (s : Size a c) (f : Face a c (a-4) n P)
    (h : on n .p) (u : cleared n m .p)
    (law : VoidLaw a c (a-4) m) : pair a c P (3*a+(c-2)) (4*a-5) := by
  have := s.width;have := s.offset
  refine both (f.stamp.has .p h) (f.tip rfl) (by omega) (by omega) (by omega)
    (law (P:=duo a c P (3*a+(c-2)) (4*a-5)) ?_ ?_ (fun _ p=>p.2 (.inl rfl)))
  · have g := f.toScar.play s (atBound s .p).2.2
    refine ⟨⟨g.toFrame.keep (by omega),g.lo,g.hi,g.odd,?_,?_,?_⟩,?_,
      fun _ p=>g.roof _ p.1,fun _ p=>g.start _ p.1⟩
    · exact fun _ j t=>survives (g.fullB _ j t) (by omega) (by omega)
    · exact fun _ j t=>⟨fun p=>(g.fullC _ j t).mp p.1,
        fun h=>survives ((g.fullC _ j t).mpr h) (by omega) (by omega)⟩
    · exact fun _ j t y=>survives (g.fullD _ j t y) (by omega) (by omega)
    exact fun _ j t=>survives (g.lowD _ j t) (by omega) (by omega)
  exact (f.stamp.after s .p u).preserves (fun _ _ _ _=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩)

#print axioms Face.dropTop

end
end NearPass.Index
