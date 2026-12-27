import ICenterOdd
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure Need (a c r d i : Nat) (P : Board) extends Pocket a c r d i P where
  many : 2≤i
  east : Layers.right a r P i%2=1
  bad : left a P i%2=0 ∨ cs a P 0 i%2=0
  last : P (2*a-1)
  tip : P (2*a)

theorem Need.moveB (g : Shape a c r d m) (f : Need a c r d i P) (w : left a P i%2=0) :
    ∃ j, 1≤j ∧ j<i ∧ T a P j ∧ cs a (cut a c P (a+j)) 0 i=1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early; have := f.many
  obtain ⟨j,l,h,p,key⟩ : ∃ j, 1≤j ∧ j<i ∧ T a P j ∧ (j=1 ∨ ¬T a P 1) := by
    by_cases b : T a P 1
    · exact ⟨1,by omega,by omega,b,.inl rfl⟩
    have p : T a P 0 := f.row.2.2 _ f.tip _ (.inr (by omega)) (by unfold D; omega)
    have u : pop (T a P) 1 i≠0 := by
      unfold left at w; rw [Gap.add _ (j:=1) (by omega) (by omega),bitPop,bit1 p] at w; omega
    obtain ⟨j,l,h,q⟩ := popPoint u
    exact ⟨j,l,h,q,.inr b⟩
  refine ⟨j,l,h,p,popSingle (x:=0) (by omega) (by omega)
    ⟨f.tip,by unfold D; omega⟩ ?_⟩
  intro z _ v q
  rcases key with rfl|k
  · have := q.2; unfold D at this; omega
  exact Nat.eq_zero_of_not_pos fun e=>k
    (f.row.2.2 _ q.1 _ (.inr (by omega)) (by unfold D; omega))

theorem Need.answer (g : Shape a c r d m) (f : Need a c r d i P) :
    ∃ y, P y ∧ Red a c r d i (cut a c P y) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have z := f.east; have := f.early; have := f.many
  by_cases w : left a P i%2=0
  · obtain ⟨j,l,h,p,b⟩ := f.moveB g w
    have := takeLeft g.frame f.early h p (c:=c)
    exact ⟨a+j,p,f.above (by omega),f.many,by omega,by omega,by omega,
      ⟨f.last,by unfold D; omega⟩,⟨f.tip,by unfold D; omega⟩⟩
  have u := f.bad.resolve_left w
  have q : pop (C a P) 1 i≠0 := by
    unfold cs at u
    have b : C a P 0 := f.tip
    rw [Gap.add _ (j:=1) (by omega) (by omega),bitPop,bit1 b] at u; omega
  obtain ⟨j,l,h,p⟩ := popPoint q
  have := takeC g.frame f.early h p (c:=c)
  exact ⟨2*a+j,p,f.above (by omega),f.many,by omega,by omega,by omega,
    ⟨f.last,by unfold D; omega⟩,⟨f.tip,by unfold D; omega⟩⟩

theorem Need.fail (g : Shape a c r d m) (f : Need a c r d i P)
    (h : ∀ Q, Red a c r d i Q → lose a c Q) : ¬lose a c P := by
  obtain ⟨y,p,l⟩ := f.answer g
  exact fun t=>deny t (x:=y) ⟨p,h _ l⟩
end
end Isle
