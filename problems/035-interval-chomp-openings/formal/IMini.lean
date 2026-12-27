import ILink
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem lift (h : D a c y x) (v : win a c (cut a c P x) y) : win a c P y :=
  ⟨v.1.1,by rw [←EvenG.redundant (P:=P) h]; exact v.2⟩

structure Mini (a c r d : Nat) (P : Board) : Prop where
  cap : ∀ z, P z → z≤2*a
  tip : P (2*a)
  base : Peak a c r d 1 (cut a c P (2*a))
  odd : tc a (cut a c P (2*a))%2=1
  parity : bot a P%2=0

theorem Mini.byTop (g : Shape a c r d m) (f : Mini a c r d P)
    (l : a<x) (u : x<2*a) (p : P x) :
    win a c (cut a c P x) a := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := f.base
  have t : cut a c P (2*a) x := (before u).mpr p
  have := tcDrop l u t c; have := f.odd
  apply lift (x:=2*a) (by unfold D; omega)
  change win a c (duo a c P x (2*a)) a
  rw [swapped,duo]
  exact rightA g (b.row.next _) ((b.rightOnly g).next _ _)
    ((before l).mpr b.pair) (by rw [under (by omega),under (by omega)]; exact f.parity) (by omega)

theorem Mini.byZero (g : Shape a c r d m) (f : Mini a c r d P) :
    win a c (cut a c P 0) m := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := f.base
  have p : cut a c P 0 m :=
    ⟨(b.neighbor g (x:=m) (by omega) (by omega)).1,by unfold D; omega⟩
  refine ⟨p,(bare ?_).mpr ?_⟩
  · intro z w
    by_cases k : z<2*a
    · by_cases l : a<z
      · have := b.cap z l ((before k).mpr w.1.1)
        exact False.elim (w.2 (by unfold D; omega))
      have := w.1.2; unfold D at this; omega
    exact False.elim (w.1.2 (.inr (.inr (by omega))))
  have := bd (a:=a) (by omega) p c; have := bd (a:=a) (by omega) (b.pin g).1 c
  have := f.parity; omega

end
end Isle
