module

public import Deletion019.SharpDeletion

@[expose] public section

namespace CheckedDeletion
open Finset

def score {R : Type} [CommRing R] [DecidableEq R] (B : Finset R) : ℕ :=
  ((B.product B).image (fun ab : R × R => 2 * ab.1 - ab.2)).card

def noAP {R : Type} [CommRing R] (B : Finset R) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2*b → a = b

def target (R : Type) [CommRing R] [DecidableEq R] (m n : ℕ) : Prop :=
  ∀ S : Finset R, S.card = 6 → noAP S → score S ≤ m →
    ∃ z ∈ S, score (S.erase z) ≤ n

def uniform (m n : ℕ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], target (ZMod p) m n

theorem integers : target ℤ 27 21 := SharpDeletion.integer_deletion
theorem primes : uniform 27 21 := SharpDeletion.prime_deletion
theorem input (m : ℕ) : uniform m 21 ↔ m ≤ 27 := SharpDeletion.sharp_input m
theorem output (n : ℕ) : uniform 27 n ↔ 21 ≤ n := SharpDeletion.sharp_output n

theorem sharp_limits : ¬ uniform 28 21 ∧ ¬ uniform 27 20 := by
  rw [input 28,output 20]
  decide

theorem endpoints :
    (let B : Finset (ZMod 37) := {14,17,26,19,25,0}
     B.card = 6 ∧ noAP B ∧ score B = 27 ∧
     (∀ z ∈ B, 21 ≤ score (B.erase z)) ∧
     [14,17,26,19,25,0].map (fun z => score (B.erase z)) = [21,21,22,23,21,22]) ∧
    (let B : Finset (ZMod 43) := {0,3,12,5,11,25}
     B.card = 6 ∧ noAP B ∧ score B = 28 ∧ ∀ z ∈ B, score (B.erase z) = 22) :=
  ⟨PilotD.d27.2,PilotD.d28.2⟩

#print axioms integers
#print axioms primes
#print axioms input
#print axioms output
#print axioms sharp_limits
#print axioms endpoints
#print axioms SharpDeletion.integer_deletion
#print axioms SharpDeletion.prime_deletion
#print axioms SharpDeletion.sharp_input
#print axioms SharpDeletion.sharp_output
#print axioms PilotD.integer_remaining
#print axioms PilotD.prime_remaining
#print axioms Score27Path.uniform_path
#print axioms Score27Pilot.E.integer_chartE
#print axioms Score27Pilot.E.prime_chartE
#print axioms PilotD.normalized
#print axioms SharedD.exclude_chart
#print axioms PilotA.exclude
#print axioms PilotB.exclude
#print axioms PilotC.exclude
#print axioms PilotA.altered
#print axioms PilotB.altered
#print axioms PilotC.altered
#print axioms PilotD.changed
end CheckedDeletion
