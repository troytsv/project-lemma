import GHoleFree
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def available (a d i z : Nat) := z=2*a ∨ 2*a+min i d≤z ∧ z<3*a

theorem fixedZero (g : F a c r d m s) (u : i<r) (e : d=2*m) :
    Clearing a c (bell d m) (Hole a c r d m i)
      (span (2*a+min i d) (3*a+min i d)) (span (3*a+min i d) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; unfold span at h; omega
  · intro x y h t; unfold span at h; unfold D at t; omega
  · intro x y h t; unfold span at h t; unfold D; omega
  · intro Q f; exact flag g f.front
  · intro Q f x w
    have := f.free g w; have := f.toPost.size _ w.1
    unfold span; omega
  · intro Q f x h _; unfold span at h; exact f.step g (by omega)
  intro Q f z h p; unfold span at h
  refine ⟨2*a+min i d,⟨by omega,by omega⟩,
    f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

theorem freeZero (g : F a c r d m s) (u : i<r) (e : d≠2*m) :
    Clearing a c (bell d m) (Hole a c r d m i)
      (available a d i) (span (3*a) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; unfold available span at h; omega
  · intro x y h t; unfold available span at h; unfold D at t; omega
  · intro x y h t; unfold span at h; unfold available at t; unfold D; omega
  · intro Q f; exact flag g f.front
  · intro Q f x w
    have := f.free g w; have := f.toPost.size _ w.1
    unfold available span; omega
  · intro Q f x h _; unfold available span at h; exact f.step g (by omega)
  intro Q f z h p; unfold span at h
  refine ⟨2*a,.inl rfl,f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

theorem tallyFree (g : F a c r d m s) (h : 0<i) :
    tally (3*a+i) (available a d i) P=bit P (2*a)+pop P (2*a+min i d) (3*a) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold tally
  rw [Gap.add _ (j:=2*a+1) (by omega) (by omega)]
  congr 1
  · rw [←bitPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; unfold available
    exact ⟨fun p=>⟨p.2,by have := p.1; omega⟩,fun p=>⟨by have := p.2; omega,p.1⟩⟩
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro z l u; unfold available
  exact ⟨fun p=>⟨p.2,by have := p.1; omega⟩,fun p=>⟨.inr p.2,p.1⟩⟩

end
end EvenG
