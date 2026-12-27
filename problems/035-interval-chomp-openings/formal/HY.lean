import HYReturn
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem highY (g : Frame a c r d) (s : YField a c r d P)
    (p : T a P 0) (h : T a P (a-3)) : calm a r d P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  rintro i u ⟨_,b,j,m,w,e⟩
  have := m.le p
  have := s.lid j w.2.1 w.2.2.1
  have := Nat.le_of_not_gt (fun y => w.2.2.2 _ y (by omega) h)
  omega

theorem yMove (g : Frame a c r d) (hc : 6≤c) (f : Ready a c d P)
    (p : T a P 0) (top : ∀ j, r≤j → j<a-2 → T a P j) :
    goodAt a c (triple a) P (a-2) ↔
      bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  let Q := cut a c P (a-2)
  have s := middleCut g f
  have pt (j) (l : r≤j) (u : j<a-2) : T a Q j :=
    (endCut g (by omega) (by omega) (by omega)).mpr ⟨top _ l u,u⟩
  have free : calm a r d Q :=
    highY g s ((endCut g (by omega) (by omega) (by omega)).mpr ⟨p,by omega⟩)
      (pt _ (by omega) (by omega))
  have val : high a r Q=a-2-r := by
    unfold high
    rw [EvenBase.truncate (v:=a-2) (by intro j l u; exact ⟨s.lid j u,pt j l⟩)]; omega
  have b : bs a Q 0 a=bs a P 0 (a-2) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l u; rw [endCut g (by omega) (by omega) u,and_iff_right l]
  have t : cs a Q 0 a=cs a P (r-2) (a-2) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l u; exact and_congr_right fun _=>by unfold D; omega
  rw [goodAt,and_iff_right (f.ends g (by omega) (by omega)),←b,←t]
  exact ⟨(playY g hc s).1,fun w=>(playY g hc s).2 ⟨w.1,w.2,free,.inr (.inl (show high a r Q%2=1 by omega))⟩⟩

#print axioms playY
#print axioms yMove

end
end EvenH
