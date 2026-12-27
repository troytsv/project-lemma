import Shelf
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Shelf.early (_s : Shelf a c r m P) (h : x≤r) :
    cut a c P x=cut a c (tuck a r P) x := by
  funext y; apply propext
  exact ⟨fun p => ⟨⟨p.1,by have := p.2; unfold D at *; omega⟩,p.2⟩,fun t => ⟨t.1.1,t.2⟩⟩

theorem Shelf.lose (σ : Pass a c) (s : Shelf a c r m P) (h : x≤r)
    (u : Loss a c σ.J (tuck a r P)) : failed a c σ.J P x := by
  unfold failed
  rw [s.early h]
  exact fun q => (recursion.mp u).2 ⟨x,s.base.floor _ (Nat.lt_of_le_of_lt h s.rd),q⟩

theorem Shelf.late (σ : Pass a c) (s : Shelf a c r m P) (d : r<x) (u : x<a)
    (l : m-1≤j) (g : j≤m) (b : left a (tuck a r P) j%2=0) : failed a c σ.J P x := by
  have := s.away; have := s.length; have := s.size; have := s.a0
  let R := tuck a r P
  let Q := duo a c R x j
  have f := s.base
  have z : endRow a Q := by
    intro k h
    have t := cutFloor f.toCeiling u h.1
    have v := cutFloor (f.stay x) (by omega) h
    omega
  have e : ∀ i, r≤i → i<a → ¬T a Q i := by
    intro i h t p
    have := (chop s.toRange d u t).mp p.1
    have := (hitHigh s.toRange (by omega) (by omega) h t).mp p
    omega
  have la : low a r Q%2=0 := by
    unfold Q duo
    rw [leftAfter s.toRange (by omega) (by omega),(chopL s.toRange d u).prefix (by omega)]
    exact b
  have rb : high a r Q=0 := pop0 e
  have q : cut a c R x j := ⟨f.floor _ (by omega),by unfold D; omega⟩
  have k : Split a c r Q := ⟨((f.stay _).stay _).field z,fun _ _ _ i h t p => False.elim (e i h t p)⟩
  apply reply (y:=j) ⟨s.floor _ (by omega),by unfold D; omega⟩
  rw [swap]
  unfold duo; rw [s.early (x:=j) (by omega)]
  change Loss a c σ.J (duo a c R j x)
  rw [swap]
  have n : bot a R=a := f.down
  have := bd u (f.floor x u) c
  have := bd (a:=a) (by omega) q c
  have g0 : bot a Q%2=0 := by unfold Q duo R; unfold R at *; omega
  rcases σ.law s.toParams with e0|⟨_,t⟩
  · rw [e0]; exact (loss k).mpr (.inl ⟨g0,la,by rw [rb]⟩)
  have d0 : LowBoard a c r Q := by
    refine ⟨k.toField,?_⟩
    intro i p
    have := k.bound i p
    by_cases v : i<a+r
    · exact v
    exact False.elim (e (i-a) (by omega) (by omega) (by unfold T; rwa [Nat.add_sub_of_le (by omega : a≤i)]))
  exact (t.lowTest d0).mpr ⟨g0,la,t.twoSafe d (by omega) f.floor (.inl (by have := t.coord; omega))⟩

theorem Shelf.topLt (s : Shelf a c r m P) (p : top a P i) : i<a := by
  have := s.bound (2*a+i) p; omega
theorem Shelf.touch (s : Shelf a c r m P) (j i) :
    top a (cut a c P (2*a+j)) i ↔ top a P i ∧ i≠j := by
  refine ⟨fun h => ⟨h.1,fun e => h.2 (.inl (by rw [e]))⟩,fun h => ⟨h.1,?_⟩⟩
  have := s.topLt h.1; have := h.2; unfold D; omega

theorem Shelf.upLoss (s : Shelf a c r m P) (h : r≤j) (q : top a P j) :
    above a r (cut a c P (2*a+j))+1=above a r P :=
  popDrop h (s.topLt q) q (fun i _ _ => s.touch j i)

theorem Shelf.onB (s : Shelf a c r m P) (h : j<a) (i : Nat) :
    top a (cut a c P (a+j)) i ↔ top a P i ∧ (i<j ∨ j+r≤i) := by
  apply and_congr_right; intro p
  have := s.topLt (i:=i) p
  have := s.eq
  unfold D; omega

theorem Shelf.onPair (s : Shelf a c r m P) (u : i<a) (v : j<a) (k : Nat) :
    top a (drop2 a c P i j) k ↔ top a P k ∧ (k<i ∨ i+r≤k) ∧ (k<j ∨ j+r≤k) := by
  unfold drop2 duo
  rw [(s.stay (by omega)).onB v,s.onB u,and_assoc]
end
end Layers
