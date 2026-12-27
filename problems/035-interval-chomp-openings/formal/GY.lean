import GLaneEven
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure Stage (a c r d : Nat) (P : Board) : Prop where
  row : GRow a c d P
  base : ∀ i, i≤d+1 → P i
  gone : ¬P (a-2)
  even : bot a P%2=0
  far : ∀ j, j<a → T a P j → j<a-2
  roof : ∀ z, 2*a≤z → P z → 2*a+r-2≤z ∧ z<3*a-2

theorem Ystart (g : F a c r d m s) (f : Full a c d P) :
    Stage a c r d (cut a c P (a-2)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := bottom g f
  have := bd (a:=a) (x:=a-2) (by omega) (f.2.1 _ (by omega) (.inr (by omega))) c
  refine ⟨(row f).cutAt (by omega),fun _ l=>(before (by omega)).mpr (headA g f l),
    fun u=>u.2 (.inl rfl),by omega,?_,?_⟩
  · intro j h t; have := t.2; unfold D at this; omega
  intro z h t; have := t.2; unfold D at this; omega

theorem Stage.up (f : Stage a c r d P) (g : F a c r d m s) (l : a≤x) :
    Stage a c r d (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨f.row.cutAt (by omega),fun _ k=>(before (by omega)).mpr (f.base _ k),
    fun h=>f.gone h.1,by rw [intact]; exact f.even,
    fun j h p=>f.far j h p.1,fun _ u p=>f.roof _ u p.1⟩

theorem Stage.lim (f : Stage a c r d P) (p : P x) : x<3*a := by
  by_cases h : x<2*a
  · omega
  have := f.roof x (by omega) p; omega

theorem Stage.clear (f : Stage a c r d P) (g : F a c r d m s) (l : i≤d+1)
    (z) (p : cut a c P i z) : z<2*a := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  apply Nat.lt_of_not_ge; intro k
  have := f.roof _ k p.1
  exact p.2 (by unfold D; omega)

theorem Stage.after (f : Stage a c r d P) (g : F a c r d m s) (l : i<m) :
    Lane a c r d m i (cut a c P i) ∧ low a r (cut a c P i)=left a P i ∧
      high a r (cut a c P i)=right a r P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨⟨f.row.cutAt (by omega),f.clear g (by omega),l,?_⟩,?_,?_⟩
  · intro j h t; have := t.2; unfold D at this; omega
  · unfold low left
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j u h; rw [hitLow g.toRange (by omega) h]; simp
  unfold high right
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro j u h; rw [hitHigh g.toRange (by omega) (by omega) u h]; simp [h,Nat.add_comm]

end
end EvenG
