import EdgePassDefs
namespace EdgeEnds
open Interval Rim EdgePass
noncomputable section

def Clear (a c : Nat) (P : Board) := ∀ x, P x → plain a c x
def Below (a c m : Nat) (P : Board) := ∀ x, P x → plain a c x ∨ a+c+2≤x ∧ x<m
def AllLow (a c : Nat) (P : Board) := ∀ x, x<a+4-2*c → P x
def MinZ (a c t : Nat) (P : Board) := a+3≤t ∧ t<a+c+1 ∧ P t ∧ ∀ x, a+2≤x → x<t → ¬P x

structure BaseSupport (a c : Nat) : Prop where
  seven : ∀ {P}, Shut a c P → Clear a c P → front P=7 → normal (back a P) →
    N c P%2=0 → O a c P%2=1 → Z a c P%2=0 → Good a c P
  eight : ∀ {P t}, Shut a c P → Deck a c P → MinZ a c t P → (edge a P=0 ∨ edge a P=2) →
    N c P%2=(t-a-2)%2 → O a c P%2=1 → Z a c P%2=1 → Good a c P
  emptyToe : ∀ {P}, Shut a c P → Deck a c P → toe a P=1 → edge a P=0 →
    N c P%2=0 → O a c P%2=1 → Z a c P%2=1 → Good a c P
  qOdd : ∀ {P}, Shut a c P → Clear a c P → front P=7 → twoBit (back a P) →
    N c P%2=0 → O a c P%2=1 → Z a c P%2=1 → Good a c P
  two : ∀ {P}, Shut a c P → Floor a c P → AllLow a c P → Below a c (2*a+2) P →
    edge a P=1 → toe a P=1 → Z a c P%2=1 → pop P (a+c+2) (2*a+2)%2=0 → Good a c P
  three : ∀ {P}, Shut a c P → Floor a c P → AllLow a c P → Below a c (2*a) P →
    edge a P=1 → toe a P=0 → Z a c P%2=1 → pop P (a+c+2) (2*a)%2=0 → Good a c P
  narrow : ∀ {P}, Shut a c P → Floor a c P → AllLow a c P → Below a c (2*a) P →
    edge a P=0 → toe a P=0 → (∀ x, a+3≤x → x<a+c+1 → (P x ↔ x≠a+c-1)) →
    pop P (a+c+2) (2*a)%2=1 → Good a c P

structure Support (a c : Nat) : Prop extends BaseSupport a c where
  leftGap : ∀ {P}, Shut a c P → Floor a c P → AllLow a c P → Below a c (2*a) P →
    ¬P a → P (a+1) → toe a P=1 → Z a c P%2=0 →
    (∀ x, a+c+2≤x → x<2*a → P x) → Good a c P
end
end EdgeEnds
