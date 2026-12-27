import HBandLower
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem takeRight (g : Frame a c r d)
    (l : r+i≤j) (h : j<a) (p : T a P j) :
    left a (cut a c P (a+j)) i=left a P i ∧
    right a r (cut a c P (a+j)) i+1=right a r P i ∧
    cs a (cut a c P (a+j)) 0 i=cs a P 0 i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨popEq ?_,popDrop l h p (fun y _ u=>topMove h u),popEq ?_⟩
  · intro y _ u; rw [topMove h (by omega),and_iff_left (by omega)]
  intro y _ u; exact and_iff_left (by unfold D; omega)

theorem takeLeft (g : Frame a c r d) (v : i<c-1) (h : j<i) (p : T a P j) :
    left a (cut a c P (a+j)) i+1=left a P i ∧
    right a r (cut a c P (a+j)) i=right a r P i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨popDrop (Nat.zero_le _) h p (fun y _ u=>topMove (by omega) (by omega)),popEq ?_⟩
  intro y l u; rw [topMove (by omega) u,and_iff_left (by omega)]

theorem takeC (g : Frame a c r d) (v : i<c-1) (h : j<i) (p : C a P j) :
    left a (cut a c P (2*a+j)) i=left a P i ∧
    right a r (cut a c P (2*a+j)) i=right a r P i ∧
    cs a (cut a c P (2*a+j)) 0 i+1=cs a P 0 i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨popEq (fun y _ u=>skipC (by omega) (by omega)),
    popEq (fun y _ u=>skipC (by omega) u),popDrop (Nat.zero_le _) h p ?_⟩
  intro y _ u; exact and_congr_right fun _=>by unfold D; omega

theorem takeU (g : Frame a c r d) (s : Band a c r d i P) (z : left a P i%2=1) :
    ∃ j, j<i ∧ T a P j ∧ cs a (cut a c P (a+j)) 0 i=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have := s.early
  by_cases q : T a P 0
  · refine ⟨0,by have := s.two; omega,q,pop0 ?_⟩
    intro y _ h p; have := p.2; unfold D at this; omega
  obtain ⟨j,_,u,t⟩ := popPoint (show left a P i≠0 by omega)
  refine ⟨j,u,t,pop0 ?_⟩
  intro y _ h p
  exact q (s.row.2.2 _ p.1 _ (.inr (by omega)) (by unfold D; omega))

end
end EvenH
