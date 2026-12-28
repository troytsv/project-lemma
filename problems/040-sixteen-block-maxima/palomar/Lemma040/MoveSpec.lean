module

public import Lemma040.Question

@[expose] public section

/- Independent physical interface. A mask denotes a subset of sixteen labels.
   First undo the last move b, then the preceding move a. The two remaining
   weight problems have independent units, weights and ordered scalar types. -/
namespace Moves
open Std Lean.Grind

structure Floor where
  inclusive : Bool
  num : Nat
  den : Nat

def admissible (c : Floor) (F : List Nat)
    {M : Type} [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M] [LT M] [LawfulOrderLT M]
    (u : Nat → M) (scale : M) : Prop :=
  (∀ r ∈ F, 0 ≤ u r) ∧ 0 < scale ∧
  (∀ r ∈ F, (F.map (fun t => Question.entry r t • u t)).sum ≤ (3 : Nat) • scale) ∧
  (if c.inclusive then c.num • scale ≤ c.den • (F.map u).sum
   else c.num • scale < c.den • (F.map u).sum)

def two (early late : Floor) (base : List Nat) (out : List (List Nat)) : Prop :=
  Question.legal base ∧
  (∀ T ∈ out, Question.legal T ∧ T.length = base.length + 2) ∧
  ∀ F, Question.legal F → ∀ b ∈ F, ∀ a ∈ F.erase b,
    Question.same ((F.erase b).erase a) base →
    ∀ (M : Type) [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M] [LT M] [LawfulOrderLT M]
      (u : Nat → M) (s : M), admissible early (F.erase b) u s →
    ∀ (N : Type) [NatModule N] [LE N] [IsPreorder N] [OrderedAdd N] [LT N] [LawfulOrderLT N]
      (v : Nat → N) (t : N), admissible late F v t →
      ∃ T ∈ out, Question.same F T

end Moves
