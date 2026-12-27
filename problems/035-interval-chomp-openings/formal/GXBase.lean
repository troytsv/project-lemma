import GCSeal
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

abbrev Current (a c d m : Nat) := Front a c (coast a d m) 0
def shelf (r i : Nat) := if i=0 then r+2 else r+1

structure Crest (a c r d m : Nat) (P : Board) : Prop where
  free : d≠2*m
  front : Current a c d m P
  head : ∀ j, j<m-2 → P j
  full : ∀ z, r+1≤z → z<a+(m-2) → P z

structure Wash (a c r d m i : Nat) (P : Board) : Prop where
  free : d≠2*m
  front : Current a c d m P
  limit : i<m-2
  head : ∀ j, j<m-2 → (P j ↔ j≠i)
  full : ∀ z, shelf r i≤z → z<a+i → P z
  cap : ∀ z, P z → z<a+i ∨ 2*a-m+i≤z ∧ z<2*a+i

theorem leadFull (u : ∀ j, j<m-2 → P j) (h : t<m) : lead m P t=t := by
  unfold lead; rw [popfull (fun _ _ l=>u _ (by omega))]; omega

theorem leadDrop (g : F a c r d m s) (u : i<m-2) (p : P i) (h : t<m) :
    lead m (cut a c P i) t + (if i<t then 1 else 0) = lead m P t := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold lead
  split
  · have y := popDrop (l:=0) (r:=min t (m-2)) (Q:=cut a c P i) (by omega)
      (by omega) p (by intro j _ w; exact and_congr_right fun _=>by unfold D; omega)
    omega
  rw [show pop (cut a c P i) 0 (min t (m-2))=pop P 0 (min t (m-2)) from
    popEq (by intro; intros; apply before; omega)]
  omega

theorem Crest.silent (g : F a c r d m s) (b : Crest a c r d m P) :
    ¬wake a d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rintro ⟨t,l,h,v⟩
  rw [ite_eq_right b.free,deep,leadFull b.head h,swath] at v
  have := v.1
  have := v.2
  rw [popfull (fun z j w=>b.full z (by omega) (by omega))] at this
  omega

theorem Crest.hit (g : F a c r d m s) (b : Crest a c r d m P)
    (h : i<m-2) : Wash a c r d m i (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨b.free,b.front.cutAt (by omega),h,?_,?_,?_⟩
  · intro j k
    exact ⟨fun y=>by have := y.2; unfold D at this; omega,
      fun z=>⟨b.head _ k,by unfold D; omega⟩⟩
  · intro z l u; unfold shelf at l; split at l <;> exact ⟨b.full _ (by omega) (by omega),by unfold D; omega⟩
  intro z w; have := w.2; unfold D at this; omega
end
end EvenG
