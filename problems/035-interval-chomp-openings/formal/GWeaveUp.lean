import GWeaveTop
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.noUpper (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : a≤x) (p : win a c d m P x) : False := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have := b.small _ p.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have u : j<a := by omega
  have e := (recursion.mp p.2).2
  apply e
  have z := b.counts g; have := b.botEq
  by_cases l : j<r
  · by_cases b1 : t=1
    · have := ld (c:=c) g.toRange l (show T a P j from p.1)
      exact ⟨_,east g ((b.lane g).smallStep _) ((before (by omega)).mpr
        (b.fullR g (by omega) (by omega))) (by rw [intact]; omega) (by omega)⟩
    obtain ⟨i,k,n,q⟩ := popPoint (show high a r P≠0 by omega)
    exact ⟨a+i,(topMove u n).mpr ⟨q,by omega⟩,b.topPair g (by omega) l k n p.1 q⟩
  by_cases b1 : t=1
  · exact ⟨_,b.westUp g b1 (by omega) u p.1⟩
  obtain ⟨i,k,n,q⟩ := popPoint (show low a r P≠0 by omega)
  refine ⟨a+i,(topMove u (by omega)).mpr ⟨q,by omega⟩,?_⟩
  change lost a c d m (duo a c P (a+j) (a+i))
  rw [swapped]; exact b.topPair g (by omega) n (by omega) u q p.1

theorem Weave.lowAttack (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (l : x<t) (p : win a c d m P x) : returnTo a c r d m P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have e := (recursion.mp p.2).2
  have := b.botEq
  by_cases h : t=1
  · have k : x=0 := by omega
    subst x
    have a0 := (b.bands (r+v) (by omega)).mpr (.inr (by omega))
    have w := b.westUp g h (by omega) (by omega) a0
    apply False.elim; apply e
    refine ⟨a+(r+v),⟨a0,by unfold D; omega⟩,?_⟩
    change lost a c d m (duo a c P 0 (a+(r+v)))
    rw [swapped]; exact w.2
  have a0 : low a r (cut a c P x) = x-1 := by
    have eq : low a r (cut a c P x)=pop (fun _=>True) 1 x := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j q z
      rw [hitLow g.toRange (by omega) z,b.bands j (by omega)]
      unfold strip; simp only [true_and]; omega
    rw [eq,popfull (fun _ _ _=>True.intro)]
  by_cases j : (x-1)%2=0
  · have := bd (a:=a) (by omega) p.1 c
    exact False.elim (e ⟨_,east g ((b.lane g).smallStep _)
      ((hkeep (by omega) (by omega)).mpr ⟨b.fullR g (by omega) (by omega),by omega⟩)
      (by omega) (by omega)⟩)
  refine b.paired g (by omega) p.1 (by omega) (b.fullL g (x:=t-1) (by omega)) (by omega)
    (i:=x) (j:=v) (k:=w) (by unfold limits; omega) (by omega) ?_
    (untouched g b.last (by omega) (by omega))
  intro j h; unfold strip D; omega

end
end EvenG
