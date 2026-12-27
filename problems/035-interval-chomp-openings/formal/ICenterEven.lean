import ICenter
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Pocket.staysEven (g : Shape a c r d m) (f : Pocket a c r d i P)
    (l : 0<x) (h : x<a) (p : P x) (w : tc a (cut a c (center a c P) x)%2=0) :
    win a c (cut a c P x) 0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early; have := f.two
  have t : cut a c P x 0 := (before l).mpr (f.small g (by omega) (by omega))
  have k (z) (u : a≤z) (q : duo a c P x 0 z) : a+r+i≤z ∧ z<2*a := by
    have := f.slot g u q.1.1; have := q.2; unfold D at this; omega
  refine ⟨t,pairLoss g.toRange (P:=duo a c P x 0) ?_ ?_
    (bottomTwo h (by omega) p t f.level) ?_⟩
  · intro z q; by_cases l1 : a≤z
    · exact (k _ l1 q).2
    omega
  · intro z u q; have := k _ u q
    refine ⟨m,by omega,((f.row.next _).next _).2.2 _ q _ (.inl (by omega))
      (by unfold D; omega),?_⟩
    intro y j v; have := k _ j v; unfold D; omega
  have t1 : Isle.above a (duo a c P x 0)=tc a (cut a c (center a c P) x) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j a1 a2; rw [duo_eq,cut,center,duo_eq]
    simp only [and_assoc]
    apply and_congr_right
    intro v; have := f.slot g a1 v; unfold Gone D; omega
  rw [t1]; exact w

theorem Pocket.openZero (g : Shape a c r d m) (f : Pocket a c r d i P) :
    win a c (cut a c P 0) m := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early; have := f.two
  have p : cut a c P 0 m := ⟨f.small g (by omega) (by omega),by unfold D; omega⟩
  exact ⟨p,(bare (by
    intro z w; have := w.1.2; have := w.2; unfold D at *; omega)).mpr
      (bottomTwo (by omega) (by omega) (f.small g (by omega) (by omega)) p f.level)⟩
end
end Isle
