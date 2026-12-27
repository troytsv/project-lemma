import Transport
namespace Rim.Fans
open Interval
noncomputable section
abbrev Legal (a c : Nat) := Front a c (second a c) 0
abbrev Lose (a c : Nat) := Loss a c (fan a)
abbrev Win (a c : Nat) := Play a c (fan a) true
def ground (a c : Nat) (P : Board) := pop P 0 (a-c)
def low (a i : Nat) (P : Board) := pop P a (a+i)
def far (a c i : Nat) (P : Board) := pop P (2*a+1-c+i) (2*a-1)
def top (a i : Nat) (P : Board) := pop P (2*a) (2*a+i)
def full (a c : Nat) (P : Board) := ∀ t, t<a-c → P t
def miss (a c i : Nat) (P : Board) := ∀ t, t<a-c → (P t ↔ t≠i)
def small (a i : Nat) (P : Board) := ∀ t, P t → t<a+i ∨ 2*a≤t ∧ t<2*a+i
def split (a c i : Nat) (P : Board) := ∀ t, P t → t<a+i ∨ 2*a+1-c+i≤t ∧ t<2*a-1
def rows (a c i : Nat) (P : Board) := ∀ t, P t →
  t<a+i ∨ 2*a+1-c+i≤t ∧ t<2*a-1 ∨ 2*a≤t ∧ t<2*a+i
def least (a i : Nat) (P : Board) (u : Nat) :=
  u<i ∧ P (a+u) ∧ ∀ t, t<u → ¬P (a+t)
def last (a c i : Nat) (P : Board) (v : Nat) :=
  i≤v ∧ v<c-2 ∧ P (2*a+1-c+v) ∧ ∀ t, v<t → t<c-2 → ¬P (2*a+1-c+t)
def disjoint (a c i : Nat) (P : Board) :=
  (ground a c P%2=0 ∧ low a i P%2=0 ∧ far a c i P%2=0) ∨
  (low a i P%2=1 ∧ far a c i P%2=1 ∧ ∃ u v,
     least a i P u ∧ last a c i P v ∧ (ground a c P+u+v+1)%2=0)
def aligned (c : Nat) (H : Board) := ∀ i, 4≤i → i<c-2 → i%2=0 → (H i ↔ H (i+1))
def highPairs (c : Nat) (H : Board) :=
  aligned c H ∨
  ((∀ i, 1≤i → i<c-3 → i%2=1 → (H i ↔ H (i+1))) ∧ ¬H (c-3)) ∨
  ∃ r z, 4≤r ∧ r<z ∧ z<c-2 ∧ z%2=0 ∧ H r ∧ H z ∧
    (∀ j, z<j → j<c-2 → ¬H j) ∧ aligned c (fun j => H j ∧ j≠r ∧ j≠z)
structure Pass (a c : Nat) : Prop where
  bare : ∀ {P i}, Legal a c P → ¬P (a-1) → i<a-c → split a c i P →
    (Lose a c P ↔ disjoint a c i P)
  one : ∀ {P i}, Legal a c P → P (a-1) → i<a-c → small a i P → P a → ¬P (2*a) →
    ground a c P%2=0 → low a i P%2=1 → top a i P%2=0 → Lose a c P
  extended : ∀ {P i}, Legal a c P → P (a-1) → 1≤i → i≤c-2 → miss a c i P →
    rows a c i P → P a → ¬P (2*a) → low a i P%2=1 → top a i P%2=0 →
    far a c i P%2=0 → Lose a c P
  two : ∀ {P}, Legal a c P → P (a-1) → miss a c (c-1) P → small a (c-1) P →
    (∀ j, j<c-1 → P (a+j)) → (∀ j, j<c-1 → (P (2*a+j) ↔ j≠1)) → Lose a c P
  three : ∀ {P i}, Legal a c P → P (a-1) → i<a-c → (∀ t, P t → t<a+i) →
    P 0 → P 1 → P 2 → ¬P a → ground a c P%2=1 → low a i P%2=0 →
    ¬least a i P 2 → Lose a c P
  single : ∀ {P}, Legal a c P → P (a-1) → (∀ t, P t → t<a ∨ t=a+1) →
    P 0 → P 1 → ¬P 2 → P (a+1) → ground a c P%2=1 → Lose a c P
  four : ∀ {P}, Legal a c P → P (a-1) → full a c P → ¬P a →
    (∀ t, P t → t<2*a-1) → pop P a (2*a-1)%2=0 →
    (∀ i, 1≤i → i<c-2 → i%2=1 → (P (a+i) ↔ P (a+i+1))) →
    highPairs c (fun i => P (2*a+1-c+i)) → Lose a c P
  five : ∀ {P}, Legal a c P → P (a-1) → miss a c (c-2) P →
    (∀ t, a≤t → (P t ↔ a<t ∧ t<a+(c-2) ∨ t=2*a-1)) → Lose a c P
  six : ∀ {P}, Legal a c P → P (a-1) → P a → P (2*a) → P (2*a-1) →
    miss a c 1 P → (∀ t, P t → t≤a ∨ 2*a+2-c≤t ∧ t≤2*a) →
    far a c 1 P%2=0 → Lose a c P
  tip : ∀ {P i}, Legal a c P → P (a-1) → 2≤i → i<c-2 → i%2=0 →
    miss a c i P → rows a c i P → (∀ j, j<i → P (a+j)) →
    (∀ j, j<i → P (2*a+j)) → far a c i P%2=1 → Win a c P
end
end Rim.Fans
