import GWeaveUp
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.protect (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (p : win a c d m P x) (h : x<a) :
    (d=2*m → x≠m-1) ∧ ¬bell d m (duo a c P x 0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have z : d=2*m → x≠m-1 := by
    rintro e rfl; exact (recursion.mp p.2).1 (b.mark g e)
  refine ⟨z,?_⟩
  obtain ⟨j,l,u,k,q⟩ := b.fence g
  by_cases e : x=j
  · have := b.fullR g (x:=m) (by omega) (by omega)
    have a0 : 2*m<d := by omega
    by_cases w : x=m
    · exact shut (i:=m+1) (by omega) (by omega)
        ⟨⟨b.fullR g (by omega) (by omega),by unfold D; omega⟩,by unfold D; omega⟩
    exact shut (i:=m) (by omega) (by omega)
      ⟨⟨this,by unfold D; omega⟩,by unfold D; omega⟩
  exact shut l u ⟨⟨q,by unfold D; omega⟩,by unfold D; omega⟩

theorem Weave.oddRight (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : v<x) (h : x<a) (p : win a c d m P x) : high a r (cut a c P x)%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have n := b.botEq; have k := bd h p.1 c
  apply Classical.byContradiction; intro v0
  apply (recursion.mp p.2).2
  have f := (b.lane g).smallStep x
  by_cases u : t=1
  · have q : T a (cut a c P x) 0 :=
      ⟨(b.bands 0 (by omega)).mpr (.inl (by omega)),by unfold D; omega⟩
    refine ⟨a+0,q,?_⟩
    have w := (f.smallStep (a+0)).highOnly g (by
      intro j e w; have := (b.bands _ (by omega)).mp w.1.1; unfold strip at this
      exact w.2 (.inl (by omega)))
    refine armEven g w.1 (mt (guardUp g (by omega)).mp (recursion.mp p.2).1)
      (by rw [intact]; omega) ?_
    rw [w.2,(ld g.toRange (by omega) q).2]; omega
  exact ⟨_,west g f ((hkeep h (by omega)).mpr ⟨b.fullL g (by omega),by omega⟩)
    (by omega) (by omega) (b.protect g p h).2⟩

end
end EvenG
