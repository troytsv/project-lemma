import ITower
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Ready.first (g : Shape a c r d m) (f : Ready a c d P) (h : i<d) :
    P i ∧ bot a (cut a c P i)%2=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := f.2.1 i (by omega) (.inl h)
  have := bd (a:=a) (by omega) b c; have := f.count g
  exact ⟨b,by omega⟩

theorem Ready.late (g : Shape a c r d m) (f : Ready a c d P) (l : m≤i) (h : i<d) :
    win a c P i ↔ bs a P 0 i%2=0 ∧ cs a P (i-m) i%2=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := f.first g h
  have t : Tower a c r (cut a c P i) := by
    refine ⟨?_,?_,?_,b.2⟩
    · intro z w; have := w.2; unfold D at this; omega
    · intro z v p
      refine ⟨0,by omega,(before (by omega)).mpr (f.2.1 _ (by omega) (.inl (by omega))),?_⟩
      intro y w q; have := q.2; unfold D at *; omega
    intro z v p
    exact (f.row.next i).2.2 _ p _ (.inr (by omega))
      (by have := p.2; unfold D at *; omega)
  have u : above a (cut a c P i)=bs a P 0 i := by
    unfold bs T; rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z v w; exact and_congr_right fun _ => by unfold D; omega
  have q : pop (cut a c P i) (2*a) (2*a+r)=cs a P (i-m) i := by
    unfold cs C; rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z v w; exact and_congr_right fun _ => by unfold D; omega
  exact (and_iff_right b.1).trans ((towerLoss g.toRange t).trans (by rw [u,q]))

theorem Ready.zero (g : Shape a c r d m) (f : Ready a c d P) :
    win a c P 0 ↔ bs a P r a%2=0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := f.first g (i:=0) (by omega)
  have t : Tower a c r (cut a c P 0) := by
    refine ⟨?_,?_,?_,b.2⟩
    · intro z w; have := w.2; unfold D at this; omega
    · intro z v p
      refine ⟨m,by omega,⟨f.2.1 _ (by omega) (.inl (by omega)),by unfold D; omega⟩,?_⟩
      intro y w q; have := q.2; unfold D at *; omega
    intro z v p; exact False.elim (p.2 (.inr (.inr (by omega))))
  have u : above a (cut a c P 0)=bs a P r a := by
    unfold bs T; rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z v w; exact and_congr_right fun _ => by unfold D; omega
  have y : pop (cut a c P 0) (2*a) (2*a+r)=0 := pop0 (by
    intro z l _ p; exact p.2 (.inr (.inr (by omega))))
  exact (and_iff_right b.1).trans ((towerLoss g.toRange t).trans (by rw [u,y,and_iff_left (by decide)]))

end
end Isle
