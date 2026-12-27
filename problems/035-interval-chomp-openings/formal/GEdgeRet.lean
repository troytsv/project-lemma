import GEdgePlay
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Edge.clear (g : F a c r d m s) (f : Edge a c d m P)
    (l : m≤x) (u : x≤d) (p : P x) :
    win a c d m (cut a c P x) 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have k := f.small
  have b := f.botEq
  have t : cut a c P x 0 := (before (by omega)).mpr
    (f.on 0 (by omega) (.inl (by omega)) (by omega))
  have := bd (a:=a) (by omega) p c; have := bd (a:=a) (by omega) t c
  refine ⟨t,(bareG g ?_).mpr ⟨?_,by omega⟩⟩
  · intro z q; apply Nat.lt_of_not_ge; intro h
    have := f.upper _ h q.1.1; have := q.1.2; have := q.2
    unfold D at *; omega
  intro w
  have y := (f.live g).2.2.1
  have z := w.2.2.1
  have q : pop (duo a c P x 0) (d-m) (d+1)+1=rightN d m P := by
    apply popDrop (x:=x) (by omega) (by omega) p
    intro j h v; unfold duo
    rw [hkeep (by omega) (by omega),and_iff_left (by omega),hkeep (by omega) (by omega)]
  unfold duo at q; omega

theorem Edge.tips (g : F a c r d m s) (f : Edge a c d m P)
    (l : flank a m P%2=0) (p : P x) (h : a-3≤x) (v : x<a) :
    lost a c d m (duo a c P x (d+1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have y := f.on (d+1) (by omega) (.inl (by omega)) (by omega)
  have b := f.botEq
  have z := (before (P:=P) (x:=x) (y:=d+1) (a:=a) (c:=c) (by omega)).mpr y
  have := bd v p c; have := bd (a:=a) (by omega) z c
  obtain ⟨t,u⟩ := asArm g (P:=duo a c P x (d+1)) ((f.row.cutAt (by omega)).cutAt (by omega)) (by
    intro j k q; have := f.upper _ k q.1.1; have := q.1.2; unfold D at this; omega)
  have e : flank a m (duo a c P x (d+1))=flank a m P := by
    apply popEq
    intro j k n
    rw [duo_eq]
    exact and_iff_left (by unfold Gone D; omega)
  exact armEven g t (endOff fun h=>h.2 (.inl rfl)) (by unfold duo; omega) (by omega)

end
end EvenG
