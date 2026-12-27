import GWeavePair
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Weave.counts (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    low a r P%2=1 ∧ high a r P%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have l : low a r P=t-(1-t%2) := by
    have z : low a r P=pop (fun _=>True) (1-t%2) t := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j h k; rw [b.bands _ (by omega)]; unfold strip
      simp only [true_and]; omega
    rw [z,popfull (fun _ _ _=>True.intro)]
  have h : high a r P=(r+w)-(r+v) := by
    have z : high a r P=pop (fun _=>True) (r+v) (r+w) := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j h k; rw [b.bands _ k]; unfold strip
      simp only [true_and]; omega
    rw [z,popfull (fun _ _ _=>True.intro)]
  omega

theorem Weave.topPair (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : t%2=0) (l : x<r) (k : r≤y) (u : y<a) (p : T a P x) (q : T a P y) :
    lost a c d m (duo a c P (a+x) (a+y)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := b.counts g; have := b.botEq
  have := ld (c:=c) g.toRange l p
  have q' := (topMove (c:=c) (P:=P) (x:=x) (by omega) u).mpr ⟨q,by omega⟩
  have := hd (c:=c) g.toRange k u q'
  refine laneEven g (((b.lane g).smallStep _).smallStep _) ?_ ?_
  · unfold duo; rw [guardUp g (by omega),guardUp g (by omega)]; exact b.calm g
  unfold even duo; rw [intact,intact]; omega

theorem Weave.westUp (g : F a c r d m s) (b : Weave a c r d m t v w P)
    (h : t=1) (k : r≤y) (u : y<a) (q : T a P y) :
    win a c d m (cut a c P (a+y)) 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have := b.counts g; have := b.botEq; have := hd (c:=c) g.toRange k u q
  refine west g ((b.lane g).smallStep _) ((before (by omega)).mpr (b.fullL g (by omega)))
    (by rw [intact]; omega) (by omega) ?_
  obtain ⟨j,l,v,_,p⟩ := b.fence g
  exact shut l v ⟨(before (by omega)).mpr p,by unfold D; omega⟩

end
end EvenG
