import IRedStep
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Red.loss (g : Shape a c r d m) (f : Red a c r d i P) : lose a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  refine EvenG.closeFamily f ⟨_,f.cap⟩ (fun _ _ v=>v) ?_
  intro Q k x w
  by_cases l : x<a
  · exact False.elim (k.bottom g l w.1 w.2)
  have y := Nat.le_of_not_lt l
  have b := k.above y
  apply Need.answer g
  have := k.early; have := k.many
  have u := k.west; have r1 := k.east; have z := k.up
  rcases k.slot g y w.1 with h|⟨j,h⟩|⟨j,h⟩
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le y
    have := takeLeft g.frame k.early (j:=v) (by omega) (P:=Q) (c:=c) w.1
    by_cases p : v=0
    · have t : cs a (cut a c Q (a+v)) 0 i=0 := pop0 (by
        intro j l u q; exact q.2 (by unfold D; omega))
      exact False.elim (b.fail g (by unfold recoverable; omega) w.2)
    exact ⟨b,k.many,by omega,.inl (by omega),⟨k.last,by unfold D; omega⟩,
      ⟨k.tip,by unfold D; omega⟩⟩
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le y
    have := takeRight g.frame (i:=i) (j:=v) (by omega) (by omega) (P:=Q) (c:=c) w.1
    exact False.elim (b.fail g (by unfold recoverable; omega) w.2)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le j
  have := takeC g.frame k.early (j:=v) (by omega) (P:=Q) (c:=c) w.1
  by_cases p : v=0
  · have a0 : Q a := k.row.2.2 _ k.tip _ (.inr (by omega)) (by unfold D; omega)
    exact False.elim (b.closeAt g k.many ((before (by omega)).mpr a0)
      ((before (by omega)).mpr k.last) (by omega) (fun t=>t.2 (by unfold D; omega)) w.2)
  exact ⟨b,k.many,by omega,.inr (by omega),⟨k.last,by unfold D; omega⟩,
    ⟨k.tip,by unfold D; omega⟩⟩

theorem Pocket.oddLoss (g : Shape a c r d m) (f : Pocket a c r d i P)
    (l : 2≤i) (j : P a) (h : P (2*a-1)) (e : Layers.right a r P i%2=1) :
    lose a c P ↔ left a P i%2=1 ∧ cs a P 0 i%2=1 ∧ P (2*a) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early
  constructor
  · intro b
    by_cases w : P (2*a)
    · by_cases q : left a P i%2=0 ∨ cs a P 0 i%2=0
      · exact False.elim ((Need.fail g ⟨f,l,e,q,h,w⟩ (fun _ y=>y.loss g)) b)
      exact ⟨by omega,by omega,w⟩
    exact False.elim (f.closeAt g l j h e w b)
  rintro ⟨u,v,w⟩; exact Red.loss g ⟨f,l,u,e,v,h,w⟩

#print axioms Red.loss
#print axioms Pocket.oddLoss
end
end Isle
