import TinyEightTowerKeys
namespace Interval.Eight.Tower
noncomputable section

def kind (n t:Nat) :=
  if n=0 then 0 else if n=1 then (if t=6 then 1 else if t%2=1 then 2 else 3)
  else 4+2*(n%2)+(t%2)

def Shape (a:Nat) (P:Board) (s:Nat) :=
  ∃ t, Chain.First a P t ∧ s=kind (Chain.stock a P) (t-a)

def pt (a i:Nat) := if i<13 then a-7+i else 2*a-7+(i-13)

structure Row (a:Nat) (P:Board) (w:Nat) : Prop where
  front:Front a 8 allPts 0 P
  full:∀ i,i<a-7 → P i
  cap:∀ i,P i → i<2*a
  small:w<2^20
  read:∀ i,i<20→(w.testBit i ↔ P (pt a i))

def mayT : Nat → List Nat
  | 0 => [0]
  | 1 => [2]
  | 2 => [0,1]
  | 3 => [0,2]
  | 4 => [0,2]
  | 5 => [0,1]
  | 6 => [0,2]
  | 7 => [0,1]
  | _ => []
def mustT : Nat → List Nat
  | 0 => [0]
  | 1 => [2]
  | 2 => [0]
  | 3 => [0,2]
  | 4 => [2]
  | 5 => [0,1]
  | 6 => [0,2]
  | 7 => [0,1]
  | _ => []
def mayU : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | 2 => [0]
  | 3 => [0]
  | 4 => [1,2,3,6,7]
  | 5 => [2,3,6,7]
  | 6 => [4,5]
  | 7 => [4,5]
  | _ => []
def mustU : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | 2 => [0]
  | 3 => [0]
  | 4 => [1,3,6]
  | 5 => [2,7]
  | 6 => [4]
  | 7 => [5]
  | _ => []

def chainMask (g d q:Nat) := Chain.stable g d (if q=0 then 0 else 1) (q%2)

structure Center (a g:Nat) : Prop where
  near : ∀ {P w s}, Row a P w → Shape a P s → ∀ x,7≤x → x<a-7 →
    ∃ q,q∈mayT s ∧ (Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ (chainMask g 1 q).testBit (w%8192))
  needed : ∀ {P w s}, Row a P w → Shape a P s → ∀ q,q∈mustT s →
    ∃ x,7≤x ∧ x<a-7 ∧ (Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ (chainMask g 1 q).testBit (w%8192))
  far : ∀ {P w s}, Row a P w → Shape a P s → ∀ x,a+6≤x → x<2*a-7 → P x →
    ∃ t,t∈mayU s ∧ Shape a (cut a 8 P x) t
  drop : ∀ {P w s}, Row a P w → Shape a P s → s≠0 →
    ∃ x,a+6≤x ∧ x<2*a-7 ∧ P x ∧ ∃ t,t∈mustU s ∧ Shape a (cut a 8 P x) t
end
end Interval.Eight.Tower
