module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
An independent statement of the graph and sampling conditions. This module
imports no construction, counting argument or proof from the paper.
-/
noncomputable section
open Finset Classical
namespace DegreeSpec

variable {V : Type}

def nut [Fintype V] (G : SimpleGraph V) :=
  Nonempty V ∧ ∃ v : V → ℝ, (∀ i, v i ≠ 0) ∧
    ∀ u : V → ℝ, (∀ i, (∑ j, if G.Adj i j then u j else 0) = 0) ↔
      ∃ t : ℝ, ∀ i, u i = t * v i

def vertices (G : SimpleGraph V) :=
  ∃ f : V → Fin 2, Function.Surjective f ∧ ∀ x y, f x = f y ↔ ∃ g : G ≃g G, g x = y

def edges (G : SimpleGraph V) :=
  ∃ f : G.edgeSet → Fin 3, Function.Surjective f ∧
    ∀ e e', f e = f e' ↔ ∃ g : G ≃g G, g.mapEdgeSet e = e'

def allDegree [Fintype V] (G : SimpleGraph V) (d : ℕ) :=
  ∀ x, (univ.filter (G.Adj x)).card = d

def valid [Fintype V] (G : SimpleGraph V) (d : ℕ) :=
  nut G ∧ vertices G ∧ edges G ∧ allDegree G d

def existsAt (n d : ℕ) :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W = n ∧ ∃ G : SimpleGraph W, valid G d

def atLeast (n d : ℕ) (u : ℝ) :=
  ∃ (W I : Type) (_ : Fintype W) (_ : Fintype I),
    Fintype.card W=n ∧ u ≤ (Fintype.card I:ℝ) ∧
    ∃ G : I → SimpleGraph W, (∀ i, valid (G i) d) ∧ ∀ i j, (G i ≃g G j) → i=j

def arithmetic (n d : ℕ) := 0<d ∧ Even d ∧ ¬ Nat.Coprime n d

def minimum (d n : ℕ) := existsAt n d ∧ ∀ e, existsAt n e → d ≤ e

def below (D n : ℕ) := ∃ d ≤ D, existsAt n d

def miss (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ((range N).filter fun i => ¬ P (2*i+1)).card

def almost (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, miss P N ≤ ε * N

def typical (P : ℝ → ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ N ≥ B, miss (P c) N ≤ ε * N

def together (D k L n : ℕ) (u : ℝ) :=
  (∀ d ≤ D, (existsAt n d ↔ arithmetic n d) ∧ (arithmetic n d → atLeast n d u)) ∧
    minimum (2*n.minFac) n ∧ atLeast n (2*n.minFac) u ∧
    ∃ S : Finset ℕ, S.card=k ∧ ∀ d ∈ S, L<d ∧ existsAt n d ∧ atLeast n d u

def frequency (P : ℕ → Prop) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, |(((range N).filter P).card:ℝ) / N - r| ≤ ε

def onOdd (P : ℕ → Prop) (r : ℝ) := frequency (fun i => P (2*i+1)) r

def table {J : Type} (P : ℕ → ℕ → Prop) (D : ℕ) (a b : J → ℕ) (i : ℕ) (j : J) (d : ℕ) :=
  d ≤ D ∧ P (2*(a j+b j*i)+1) d

def permitted (r t b : ℕ) :=
  ∀ p : ℕ, Nat.Prime p → p ∣ r →
    (p ∣ t-1 ∨ p ∣ t+1) → (p ∣ b-1 ∨ p ∣ b+1) → False

def pairs (r : ℕ) :=
  ((Ioc 0 (r/2)) ×ˢ (Ioc 0 (r/2))).filter fun z => permitted r z.1 z.2

def formula (r : ℕ) : ℝ :=
  ((r:ℝ)^2 * (∏ p ∈ r.primeFactors, (1-4 / (p:ℝ)^2)) - 2*r + 1)/4

end DegreeSpec
end

/-- On a set of relative density one among odd n, the least attainable regular degree is twice the least prime factor of n. -/
theorem Lemma033Comparator.least_almost :
  DegreeSpec.almost (fun n => DegreeSpec.minimum (2*n.minFac) n) :=
  by sorry

/-- For each fixed positive even d the odd orders admitting degree d have relative density 1 − 2φ(d)/d, where φ is Euler’s totient function. -/
theorem Lemma033Comparator.degree_density :
  ∀ {d : ℕ}, 0 < d → Even d →
    DegreeSpec.onOdd (fun n => DegreeSpec.existsAt n d) (1-2*(d.totient:ℝ)/d) :=
  by sorry

/-- For odd n and d ≤ 8, existence holds exactly when d = 6 and n = 3m for an odd composite m. -/
theorem Lemma033Comparator.through_eight :
  ∀ {n d : ℕ}, Odd n → d ≤ 8 →
    (DegreeSpec.existsAt n d ↔ d=6 ∧ ∃ m : ℕ, n=3*m ∧ Odd m ∧ 3 ≤ m ∧ ¬ Nat.Prime m) :=
  by sorry

/-- Among odd n, the proportion for which the least regular degree at order 17n is 34 tends to 384/1001. -/
theorem Lemma033Comparator.seventeen_minimum :
  DegreeSpec.onOdd (fun n => DegreeSpec.minimum 34 (17*n)) (384/1001) :=
  by sorry
