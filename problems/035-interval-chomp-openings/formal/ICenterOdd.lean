import ICenterEven
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Pocket.staysOdd (g : Shape a c r d m) (f : Pocket a c r d i P)
    (k : Link a c r d 1 (center a c P)) (l : 1<x) (h : x<a) (p : P x)
    (v : tc a (cut a c (center a c P) x)%2=1) (b : P (2*a)) (u : P 1) :
    win a c (cut a c P x) 1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have q : center a c P x := by rw [center,duo_eq]; exact ⟨p,by unfold Gone D; omega⟩
  have t := k.fall g (by omega) h q v
  have mx : x<m := by
    have := t.top.2; unfold D at this
    have z := f.row.1 _ p; unfold hole at z; omega
  have r1 : cut a c (duo a c P x 1) (2*a) = cut a c (center a c P) x := by
    rw [swapped]; exact swapped a c (cut a c P 1) x (2*a)
  have w : cut a c P x 1 := (before l).mpr u
  refine ⟨w,Mini.loss g (P:=duo a c P x 1)
    ⟨?_,?_,r1.symm ▸ t,by rw [r1]; exact v,bottomTwo h (by omega) p w f.level⟩⟩
  · intro z j; have := j.2; unfold D at this; omega
  rw [duo_eq]; exact ⟨b,by unfold Gone D; omega⟩

structure Red (a c r d i : Nat) (P : Board) extends Pocket a c r d i P where
  many : 2≤i
  west : left a P i%2=1
  east : Layers.right a r P i%2=1
  up : cs a P 0 i%2=1
  last : P (2*a-1)
  tip : P (2*a)

theorem Red.bottom (g : Shape a c r d m) (f : Red a c r d i P)
    (h : x<a) (p : P x) : ¬lose a c (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.many
  have pin : P a := f.row.2.2 _ f.tip _ (.inr (by omega)) (by unfold D; omega)
  have k := f.centerLink g f.many pin f.last f.east
  have one : P 1 := f.small g (by omega) (by omega)
  intro u
  by_cases t : x=0
  · subst x; exact deny u (f.openZero g)
  by_cases z : x=1
  · subst x; exact deny u (x:=2*a) ⟨⟨f.tip,by unfold D; omega⟩,k.loss g⟩
  by_cases e : tc a (cut a c (center a c P) x)%2=0
  · exact deny u (f.staysEven g (by omega) h p e)
  exact deny u (f.staysOdd g k (by omega) h p (by omega) f.tip one)
end
end Isle
