import NearLineMiddleLowCSpec
namespace NearPass
open Interval NearRim
noncomputable section

def Twin (a c i : Nat) (P : Board) :=
  Frame a c P ∧ P a ∧ P (a+1) ∧ P (2*a) ∧ P (2*a+i) ∧
    ∀ z, P z → 2*a≤z → z=2*a ∨ z=2*a+i

structure ShortLaw (a c : Nat) : Prop where
  one : ∀ {P}, Twin a c 1 P → above a P%2=0 → ¬P (a+2) →
    P (a+(c-3)) → P (2*a-1) → H a c P (c-3)=1 →
    3≤H a c P 1 → Band.pairs P (a+3) (a+(c-3)) → Loss a c off P
  two : ∀ {P x}, Twin a c 2 P → above a P%2=0 → P (a+2) → P (2*a-1) →
    H a c P 2%2=0 → 3≤x → x≤c-2 → H a c P x=1 → U a P x%2=0 → Loss a c off P
  empty : ∀ {P}, Twin a c 2 P → above a P%2=0 → P (a+2) → H a c P 2=0 →
    (∃ i, 3≤i ∧ i<c-2 ∧ P (a+i)) → Loss a c off P
  last : ∀ {P}, Twin a c 2 P → above a P%2=1 → ¬P (2*a-1) → ¬Loss a c off P

end
end NearPass
