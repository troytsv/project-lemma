import IRiftClear
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem tallyLow (g : Zone a c r d m s) (l : s<i) (u : i<r) :
    tally (3*a+i) (freeLow a s i) P=cs a P s i+bit P (3*a+(s-1)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  unfold tally cs C; rw [Gap.add _ (j:=3*a+(s-1)) (by omega) (by omega),←offsetPop]
  congr 1
  · apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z v h; unfold freeLow
    exact ⟨fun p=>⟨p.2,by have := p.1; omega⟩,fun p=>⟨.inl p.2,p.1⟩⟩
  rw [←bitPop]
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro z v h; unfold freeLow
  exact ⟨fun p=>⟨p.2,by have := p.1; omega⟩,fun p=>⟨.inr (by have := p.2; omega),p.1⟩⟩

theorem Rift.loss (g : Zone a c r d m s) (b : Rift a c r d s i P) :
    lose a c P ↔ tight a s m P ∧
      ds a P s i%2=0 ∧ cs a P s i%2=bit P (3*a+(s-1)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have l := b.large; have u := b.small
  by_cases v : tight a s m P
  · have j : bounded P := ⟨3*a+i,fun z p=>by have := b.ceiling g z p; omega⟩
    have e := (clearRift g u l).loss (P:=P) ⟨b,v⟩ j
    rw [tallyLow g l u,tallySpan _ (by omega),offsetPop] at e
    have k : pop (fun z=>P (3*a+z)) s i=ds a P s i := rfl
    rw [k] at e
    rw [lose,e,and_iff_right v]
    rcases digit P (3*a+(s-1)) with h|h <;> omega
  refine iff_of_false ?_ (fun t=>v t.1)
  exact ((b.stop g).mpr (by unfold tight at v; omega)).block

#print axioms Rift.loss
end
end Isle
