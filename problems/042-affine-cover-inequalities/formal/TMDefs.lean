import GCDefs
import CCContacts

/-! Original labels W and weights x never change on passing to smaller traces. -/
namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable (I : Finset ι) (F : ι → Finset α) (W : Finset α) (x : ι → ℝ) (U : Finset α)

/-- Only for the terminal problem. There is no discount for whole columns. -/
noncomputable def Q : ℝ :=
  19 * (U.card : ℝ) / 4 + cost (active I F U) (orig F W) x - 21 * (rank I F U : ℝ)

/-- The disappearing IDs are indexed by their current, nonempty traces. -/
def dead (I : Finset ι) (F : ι → Finset α) (U S : Finset α) : Finset ι :=
  (active I F U).filter fun i => F i ∩ U ⊆ S

noncomputable def lost (S : Finset α) : ℝ := cost (dead I F U S) (orig F W) x

/-- A negative restriction which has no negative proper restriction. -/
structure Minimal : Prop where
  traces : Traces I F W x U
  neg : Q I F W x U < 0
  smaller : ∀ V ⊂ U, 0 ≤ Q I F W x V

/-- Loss against every original choice budget, including deletion of all of U. -/
def Deletion : Prop :=
  ∀ S ⊆ U, S.Nonempty → ∀ k : ℕ, rank I F S ≤ k →
    0 ≤ Q I F W x (U \ S) ∧
    Q I F W x (U \ S) =
      Q I F W x U - lost I F W x U S - 19 * (S.card : ℝ) / 4 +
        21 * ((rank I F U : ℝ) - (rank I F (U \ S) : ℝ)) ∧
    Q I F W x (U \ S) <
      21 * (k : ℝ) - 19 * (S.card : ℝ) / 4 - lost I F W x U S

structure Failure : Prop extends Minimal I F W x U where
  nonempty : U.Nonempty
  covered : Covered I F U
  unsplit : Unsplit I F U
  critical : Critical I F U
  order : 2 * rank I F U ≤ U.card + 1
  deletion : Deletion I F W x U

end CriticalJoin.Terminal
