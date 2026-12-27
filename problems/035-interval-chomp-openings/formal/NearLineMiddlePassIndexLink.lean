import NearLineMiddlePassIndexC1
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Gate.matched (s : Size a c) (g : Gate a c P) (r : Wide a c i)
    (d : Stamp a c P n) (b : Flag) (m : Nat) (l : on n b)
    (u : cleared n m b) (v : on m .p=false) (law : Law a c i m) :
    pair a c P (2*a+i) (atPoint a c b) := by
  have := s.width;have := s.offset
  have j := r.1;have := r.2.1;unfold k at j
  have w := atBound s b
  exact both (g.pick s r) (d.has b l) (by omega) (by omega) (by omega) (g.free s r d b u v law)

theorem Gate.canPair (s : Size a c) (law : CoverLaw a c)
    (f : Gate a c P) (r : Wide a c i) (j : k a c<i)
    (d : Stamp a c P n) (l : on n .z) (w : on n .y=false) (h : on n .x=false)
    (u : on n .o=false) : pair a c P (2*a+i) (2*a+1) := by
  have := s.width;have := s.offset;have := r.2.1
  unfold k at j
  have g := f.wide s r
  exact both (f.pick s r) (f.row _ (by omega) (by omega)) (by omega) (by omega) (by omega)
    (law.can (g.1.canopy s g.2 (d.wide s r) j l w h u))

theorem Face.canPair (s : Size a c) (law : CoverLaw a c) (f : Face a c i n P)
    (r : k a c<i) (b : Flag) (m : Nat)
    (h : on n b) (d : cleared n m b) (p : on m .z) (v : on m .y=false)
    (u : on m .x=false) (g : on m .o=false) (y : atPoint a c b<3*a) :
    pair a c P (atPoint a c b) (2*a+1) := by
  have := s.width;have := s.offset
  have := atBound s b
  have t := Live.play s (show Live a c i P from ⟨f.toScar,f.tip⟩) (atBound s b).2.2
  exact both (f.stamp.has b h) (f.before s (by omega) (by omega)) (by omega) (by omega) (by omega)
    (law.can (t.1.canopy s t.2 (f.stamp.after s b d) r p v u g))

theorem peakZX (s : Size a c) (pr : Anchor.Pen.Law a c) (k : Peak a c) (law : CoverLaw a c) :
    Law a c (a-4) 21 := by
  have := s.width; have := s.offset
  apply peak21 s pr k
  intro P f
  exact refute (f.canPair s law (by unfold NearPass.k;omega) .x 17 rfl rfl rfl rfl rfl rfl
    (by simp [atPoint];omega)).2

#print axioms peakZX

end
end NearPass.Index
