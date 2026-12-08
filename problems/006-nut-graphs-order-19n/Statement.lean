import Specification
import Spectrum

/-!
# Problem 006 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Geometry.lean` for `graph` on n layers of 19 vertices
and `formal/Specification.lean` for the adjacency kernel and orbit counts.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Nut19.family`. -/
def claim_odd_cycle_family : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → Nut19.ExistsNutOfOrder (19 * n)

/-- Proof: `Nut19.listed_orders`. -/
def claim_fifteen_listed_orders : Prop :=
  ∀ m ∈ ([4313, 5377, 9101, 9557, 11153, 11761, 23237, 42617, 45581, 69521, 72257, 81377, 110333,
    114817, 145217] : List ℕ), Nut19.ExistsNutOfOrder m

/-- Proof: `Nut19.kernel_shape`. -/
def claim_real_kernel : Prop :=
  ∀ {n : ℕ} [NeZero n], 3 ≤ n → Odd n → ∀ f : Nut19.V n → ℝ, Nut19.InAdjKernel (Nut19.graph n) f ↔ ∃
    c : ℝ, ∀ v, f v = c * Nut19.profile v

/-- Proof: `Nut19.graph19_hasVertexOrbits`. -/
def claim_vertex_orbits : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → Nut19.HasVertexOrbits (Nut19.graph n) 2

/-- Proof: `Nut19.graph19_hasEdgeOrbits`. -/
def claim_edge_orbits : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → Nut19.HasEdgeOrbits (Nut19.graph n) 3

end RefereeStatement
