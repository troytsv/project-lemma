import IPocketEven
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- The board used after the cross response 1,2a. -/
abbrev center (a c : Nat) (P : Board) := duo a c P 1 (2*a)

theorem afterOne (g : Shape a c r d m) (h : a<z) (u : z<2*a) :
    center a c P z ↔ P z ∧ a+r<z := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  rw [center,duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega

theorem Pocket.centerCount (g : Shape a c r d m) (f : Pocket a c r d i P) :
    tc a (center a c P)=Layers.right a r P i := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.two; have := f.early
  unfold tc Layers.right T; rw [←offsetPop]
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro z l u; rw [afterOne g l u]
  exact and_congr_right fun p=>by have := f.slot g (by omega) p; omega

theorem Pocket.centerLink (g : Shape a c r d m) (f : Pocket a c r d i P)
    (l : 2≤i) (p : P a) (k : P (2*a-1)) (o : Layers.right a r P i%2=1) :
    Link a c r d 1 (center a c P) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have h : P 1 := f.small g (by omega) (by omega)
  refine ⟨⟨(f.row.next _).next _,.inl rfl,
    (afterOne g (by omega) (by omega)).mpr ⟨k,by omega⟩,?_,fun _=>rfl,?_⟩,
    by rw [f.centerCount g]; exact o,?_⟩
  · intro z v q; rw [center,duo_eq] at q
    have := q.2; unfold Gone D at this; omega
  · rw [center,duo_eq]; exact ⟨p,by unfold Gone D; omega⟩
  rw [center,duo,under (by omega)]
  have := bd (a:=a) (by omega) h c; have := f.level; omega

theorem Pocket.closeAt (g : Shape a c r d m) (f : Pocket a c r d i P)
    (l : 2≤i) (p : P a) (k : P (2*a-1)) (o : Layers.right a r P i%2=1)
    (v : ¬P (2*a)) : ¬lose a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  intro h
  have e : center a c P=cut a c P 1 := by
    funext z; apply propext
    rw [center,duo_eq]
    refine ⟨fun w=>⟨w.1,fun d=>w.2 (.inl d)⟩,fun w=>⟨w.1,?_⟩⟩
    have := w.2; have u : z≠2*a := fun e=>v (e ▸ w.1)
    unfold Gone D at *; omega
  apply deny h (x:=1)
  exact ⟨f.small g (by omega) (by omega),e ▸ (f.centerLink g l p k o).loss g⟩
end
end Isle
