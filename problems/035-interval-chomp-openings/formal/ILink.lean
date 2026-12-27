import IRight
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem tcDrop (l : a<x) (u : x<2*a) (p : P x) (c) :
    tc a (cut a c P x)+1=tc a P :=
  popDrop l u p (by intro y v h; exact and_congr_right fun _=>by unfold D; omega)

theorem flipWin {J : Mark} (p : P x) (d1 : ¬D a c y x)
    (w : goodAt a c J (cut a c P x) y) : goodAt a c J (cut a c P y) x := by
  refine ⟨⟨p,d1⟩,?_⟩
  change Loss a c J (duo a c P y x)
  rw [swapped]; exact w.2

theorem Link.byTop (g : Shape a c r d m) (f : Link a c r d b P) (l : a<x) (p : P x) :
    win a c (cut a c P x) 0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have u := f.limit g _ p
  have w := tcDrop l u p c; have := f.odd
  exact rightZero g (f.row.next _) ((f.rightOnly g).next _ _)
    ((before (by omega)).mpr (f.pin g)) (by rw [under (by omega)]; exact f.par) (by omega)

theorem Link.byA (g : Shape a c r d m) (f : Link a c r d b P) :
    win a c (cut a c P a) m := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have p : cut a c P a m := (before (by omega)).mpr (f.neighbor g (by have := f.kind; omega) (by omega))
  refine ⟨p,(bare ?_).mpr ?_⟩
  · intro z w; have u := (f.rightOnly g).next a c z
    by_cases q : a<z
    · exact False.elim (w.2 (by have := u q w.1; unfold D; omega))
    have := w.1.2; unfold D at this; omega
  have := bd (a:=a) (by omega) p c; rw [under (x:=a) (by omega)] at this; have := f.par; omega

theorem Link.loss (g : Shape a c r d m) (f : Link a c r d b P) : lose a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  refine EvenG.closeFamily f ⟨_,f.limit g⟩ (fun _ _ v=>v) ?_
  intro Q k x w
  have z := k.kind
  by_cases v : x=0
  · subst x
    have p := k.top
    exact False.elim (deny w.2 (flipWin p (by unfold D; omega) (k.byTop g (by omega) p)))
  by_cases u : a<x
  · exact False.elim (deny w.2 (k.byTop g u w.1))
  by_cases j : x=a
  · subst x; exact False.elim (deny w.2 (k.byA g))
  have y := bd (a:=a) (by omega) w.1 c; have := k.par
  by_cases l : tc a (cut a c Q x)%2=1
  · exact (k.fall g (by omega) (by omega) w.1 l).restore g (by omega)
  exact False.elim (deny w.2 (rightA g (k.row.next _) ((k.rightOnly g).next _ _)
    ⟨k.pair,by unfold D; omega⟩ (by omega) (by omega)))

#print axioms Link.loss
end
end Isle
