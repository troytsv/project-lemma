import IMini
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Mini.byBottom (g : Shape a c r d m) (f : Mini a c r d P)
    (l : 0<x) (h : x<a) (p : P x) : ¬lose a c (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have b := f.base
  let Q := cut a c P (2*a)
  have q : Q x := (before (by omega)).mpr p
  have y := bd h q c
  have w : bot a Q%2=0 := by unfold Q; rw [under (by omega)]; exact f.parity
  have u : bot a (cut a c Q x)%2=1 := by omega
  by_cases k : tc a (cut a c Q x)%2=0
  · intro v
    apply deny v (x:=0)
    apply lift (x:=2*a) (by unfold D; omega)
    change win a c (duo a c P x (2*a)) 0
    rw [swapped]
    exact rightZero g (b.row.next _) ((b.rightOnly g).next _ _) ((before l).mpr (b.pin g)) u k
  have low : x<m := by
    have t := b.row.1 x q; unfold hole at t
    by_cases e : x=a-1
    · have z : tc a (cut a c Q x)+1=tc a Q :=
        popDrop (by omega) (by omega) b.top
          (by intro j w u; exact and_congr_right fun _=>by unfold D; omega)
      have : tc a Q%2=1 := f.odd; omega
    obtain ⟨z,v,_,s⟩ := popPoint (show tc a (cut a c Q x)≠0 by omega)
    have := b.cap _ v s.1; have := s.2; unfold D at this; omega
  intro v
  apply deny v (x:=2*a)
  refine ⟨⟨f.tip,by unfold D; omega⟩,?_⟩
  change lose a c (duo a c P x (2*a))
  rw [swapped,duo]
  exact Link.loss g (b:=1) ⟨b.next g l (by omega),by change tc a (cut a c Q x)%2=1; omega,u⟩

theorem Mini.loss (g : Shape a c r d m) (f : Mini a c r d P) : lose a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  refine recursion.mpr ⟨fun v=>v,?_⟩
  rintro ⟨x,p,v⟩
  have h := f.cap _ p
  by_cases z : x=0
  · subst x; exact deny v (f.byZero g)
  by_cases t : x=2*a
  · subst x
    obtain ⟨i,y,k⟩ := f.base.restore g (by rw [under (by omega)]; exact f.parity)
    exact deny v (x:=i) ⟨y,k.loss g⟩
  by_cases u : a<x
  · exact deny v (f.byTop g u (by omega) p)
  by_cases l : x=a
  · subst x
    have r := f.base.top.1
    exact deny v (flipWin r (by unfold D; omega) (f.byTop g (by omega) (by omega) r))
  exact f.byBottom g (by omega) (by omega) p v

#print axioms Mini.loss
end
end Isle
