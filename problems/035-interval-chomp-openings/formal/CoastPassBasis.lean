import Lock
import CoastPassCenter
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000

structure Bounds (a c k n : Nat) : Prop extends Size a c k n where
  e : n%2=0
  l : 10≤n
  w : 3*n≤k+1

theorem bounds (s : Params a c r n) (l : 10≤n) (w : 3*n≤r) :
    Bounds a c (a-c) n := by
  have :=s.length;have :=s.cm;have :=s.even
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,s.em,l,by omega⟩

theorem room (s : Bounds a c k n) (h : earlier a c n P) :
    Room a c (base a n) P :=
  frontRoom s.region (by unfold base;have :=s.l;omega) h

theorem low (s : Bounds a c k n) (h : earlier a c n P) (l : 2*a≤x) (u : x<5*a+n-2) :
    P x := (room s h).haveAt _ l u

theorem reply (s : Bounds a c k n) (h : earlier a c n P)
    (lx : 2*a≤x) (ux : x<5*a+n-2) (ly : 2*a≤y) (uy : y<5*a+n-2)
    (distinct : ¬D a c x y) (loss : Loss a c off (duo a c P x y)) :
    Answer a c P x y := (room s h).pairOn lx ux ly uy distinct loss

theorem retain (s : Bounds a c k n) (h : earlier a c n P)
    (l : 3*a≤x) (r : 3*a≤y) : Room a c (3*a) (duo a c P x y) := by
  have :=s.l
  refine ⟨((room s h).toReady.keep s.toSize (by omega)).keep s.toSize (by omega),?_⟩
  intro t u v
  exact ⟨⟨low s h u (by omega),by unfold D;omega⟩,by unfold D;omega⟩

structure Short (a c k n : Nat) : Prop where
  odd : ∀ {i j P}, Room a c (3*a) P → i<n → i%2=1 → k≤j → j≤k+n → (j=k ∨ i+1=n) →
    (∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠j)) → (∀ t, P (4*a+t) ↔ t<i) → Loss a c off P
  endA : ∀ {P}, Room a c (3*a) P →
    (∀ t, t<a → (P (3*a+t) ↔ t≠n+1)) → (∀ t, P (4*a+t) ↔ 1≤t ∧ t≤n) → Loss a c off P

structure Gaps (a c k n : Nat) : Prop where
  pair : ∀ {P}, Room a c (3*a) P →
    (∀ t, t<a → (P (3*a+t) ↔ t≠2 ∧ t≠n)) →
    (∀ t, P (4*a+t) ↔ t<2 ∨ a≤t ∧ t<a+2) → Loss a c off P
  lag : ∀ {i j P}, Room a c (3*a) P → slot n i → 1≤j → j<i → i≤j+2 →
    (∀ t, t<a → (P (3*a+t) ↔ t≠i)) →
    (∀ t, P (4*a+t) ↔ t<i ∨ k+i<t ∧ t<a ∨ a≤t ∧ t<a+i ∧ t≠a+j) → Loss a c off P

#print axioms reply
end
end Screen.Coast
