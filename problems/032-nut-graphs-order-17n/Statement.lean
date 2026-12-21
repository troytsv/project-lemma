import NutOrderAffineCase

/-!
# Problem 032 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `NutBlocks.physical_cells`. -/
def claim_equal_cells : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → Odd n → ((∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = 17*n ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∃ (J : Type) (fJ : Fintype J) (label : V → J), @Fintype.card J fJ = 17 ∧
      (∀ i, Nat.card {x // label x=i} = n) ∧
      (∀ x y, label x=label y → ∃ g : G ≃g G, g x=y) ∧
      ∀ g : G ≃g G,
        (∀ x, ∃ h : G ≃g G, (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧ h x = g x) ∧
        ∀ x y, G.Adj x y → ∃ h : G ≃g G,
          (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧
          Sym2.mk (h x) (h y) = Sym2.mk (g x) (g y))) ↔
    (¬ Nat.Prime n ∨ n = 3 ∨ 4 ∣ n-1 ∨ 3 ∣ n-1 ∨ 5 ∣ n-1 ∨ 7 ∣ n-1 ∨ 13 ∣ n-1))

/-- Proof: `NutBlocks.cell26`. -/
def claim_cell_cap : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → Odd n → (¬ Nat.Prime n ∨ n = 3 ∨ 4 ∣ n-1 ∨ 3 ∣ n-1 ∨ 5 ∣ n-1 ∨ 7 ∣ n-1 ∨ 13 ∣
    n-1) →
    (∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = 17*n ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∃ (J : Type) (fJ : Fintype J) (label : V → J), @Fintype.card J fJ = 17 ∧
      (∀ i, Nat.card {x // label x=i} = n) ∧
      (∀ x y, label x=label y → ∃ g : G ≃g G, g x=y) ∧
      ∀ g : G ≃g G,
        (∀ x, ∃ h : G ≃g G, (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧ h x = g x) ∧
        ∀ x y, G.Adj x y → ∃ h : G ≃g G,
          (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧
          Sym2.mk (h x) (h y) = Sym2.mk (g x) (g y)) ∧
    (∀ x, (@Finset.filter V (G.Adj x) (fun _ => Classical.propDecidable _)
      (@Finset.univ V fV)).card ≤ 26))

/-- Proof: `NutBlocks.physical_minimum`. -/
def claim_least_cell_degree : Prop :=
  ∀ {p D : ℕ}, Nat.Prime p → 17 < p →
   ((∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = 17*p ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∃ (J : Type) (fJ : Fintype J) (label : V → J), @Fintype.card J fJ = 17 ∧
      (∀ i, Nat.card {x // label x=i} = p) ∧
      (∀ x y, label x=label y → ∃ g : G ≃g G, g x=y) ∧
      ∀ g : G ≃g G,
        (∀ x, ∃ h : G ≃g G, (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧ h x = g x) ∧
        ∀ x y, G.Adj x y → ∃ h : G ≃g G,
          (∃ f : Equiv.Perm J, ∀ z, label (h z) = f (label z)) ∧
          Sym2.mk (h x) (h y) = Sym2.mk (g x) (g y)) ∧
    (∀ x, (@Finset.filter V (G.Adj x) (fun _ => Classical.propDecidable _)
      (@Finset.univ V fV)).card ≤ D)) ↔
   ((18 ≤ D ∧ 3 ∣ p-1) ∨ (20 ≤ D ∧ (4 ∣ p-1 ∨ 5 ∣ p-1)) ∨
   (24 ≤ D ∧ 7 ∣ p-1) ∨ (26 ≤ D ∧ 13 ∣ p-1)))

/-- Proof: `NutPrime.sharp_order`. -/
def claim_arbitrary_actions : Prop :=
  ∀ {p D : ℕ}, Nat.Prime p → 17 < p → 2*(2*D+1)^17 < p →
   ((∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = 17*p ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∀ x, (@Finset.filter V (G.Adj x) (fun _ => Classical.propDecidable _)
      (@Finset.univ V fV)).card ≤ D)) ↔
   ((18 ≤ D ∧ 3 ∣ p-1) ∨ (20 ≤ D ∧ (4 ∣ p-1 ∨ 5 ∣ p-1)) ∨
   (24 ≤ D ∧ 7 ∣ p-1) ∨ (26 ≤ D ∧ 13 ∣ p-1)))

/-- Proof: `NutBlocks.physical_sharp`. -/
def claim_all_four : Prop :=
  ∀ B D : ℕ, D=18 ∨ D=20 ∨ D=24 ∨ D=26 →
   ∃ p > B, Nat.Prime p ∧ Odd p ∧ NutBlocks.partitionedCap p D ∧ ¬NutPrime.boundedOrder (17*p) (D-1)

/-- Proof: `NutPrime.exceptional_primes`. -/
def claim_bad_primes : Prop :=
  ∀ B D : ℕ, ∃ p > B, Nat.Prime p ∧ Odd p ∧ p%5460=5459 ∧ ¬NutBlocks.allowed p ∧
    ¬ NutPrime.boundedOrder (17*p) D

/-- Proof: `NutBlocks.exceptional_bound`. -/
def claim_necessity_on_bad_primes : Prop :=
  ∀ {p d : ℕ}, Nat.Prime p → 17<p → ¬NutBlocks.allowed p → NutPrime.boundedOrder (17*p) d →
    p ≤ 2*(2*d+1)^17

/-- Proof: `NutPrime.optimal`. -/
def claim_uniform_optimum : Prop :=
  ∀ D : ℕ, (∀ n : ℕ, 3≤n → Odd n → NutBlocks.allowed n → NutPrime.boundedOrder (17*n) D) ↔ 26≤D

/-- Proof: `NutPrime.dichotomy`. -/
def claim_fixed_cap : Prop :=
  ∀ {n D : ℕ}, Odd n → 26≤D → 2*(2*D+1)^17<n → (NutPrime.boundedOrder (17*n) D ↔ NutBlocks.allowed
    n)

/-- Proof: `NutBlocks.minimum_examples`. -/
def claim_examples : Prop :=
  (NutBlocks.partitionedCap 43 18 ∧ ¬NutBlocks.partitionedCap 43 17) ∧
    (NutBlocks.partitionedCap 239 24 ∧ ¬NutBlocks.partitionedCap 239 23) ∧
    (NutBlocks.partitionedCap 443 26 ∧ ¬NutBlocks.partitionedCap 443 25)

/-- Proof: `NutBlocks.example167`. -/
def claim_order_2839 : Prop :=
  ¬NutBlocks.partitioned 167

/-- Proof: `NutBlocks.Directed.root_sum`. -/
def claim_prime_sum : Prop :=
  ∀ {p : ℕ}, Nat.Prime p → ∀ S : Finset (ZMod p), S.Nonempty → 0 ∉ S →
    ∀ z : ℂ, z^p = 1 → (∑ x ∈ S, z^x.val) ≠ 0

/-- Proof: `NutBlocks.Directed.symbol_balance`. -/
def claim_mixed_symbol : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {S : Finset (ZMod p)}, S.Nonempty → 0 ∉ S →
    ∀ {k : ZMod p}, k ≠ 0 →
    2*(NutBlocks.Directed.symbol S Neg.neg k * NutBlocks.Directed.symbol S id k) -
      (S.card:ℂ)*(NutBlocks.Directed.symbol S Neg.neg k + NutBlocks.Directed.symbol S id k) ≠ 0

/-- Proof: `NutPrime.Cap.composite`. -/
def claim_odd_composite : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → Odd n → ¬Nat.Prime n → NutPrime.marked n 20

/-- Proof: `NutPrime.Cap.four`. -/
def claim_four_steps : Prop :=
  ∀ {n : ℕ} [NeZero n] {R : NutInc.Rel (ZMod n)}, NutBlocks.RingIndex R 4 → Odd n → NutPrime.marked
    n 20

/-- Proof: `NutBlocks.Directed.cap3`. -/
def claim_steps_3 : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], Odd p → 3 ∣ p-1 → NutPrime.marked p 18

/-- Proof: `NutBlocks.Directed.cap5`. -/
def claim_steps_5 : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], Odd p → 5 ∣ p-1 → NutPrime.marked p 20

/-- Proof: `NutBlocks.Directed.cap7`. -/
def claim_steps_7 : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], Odd p → 7 ∣ p-1 → NutPrime.marked p 24

/-- Proof: `NutBlocks.Directed.cap13`. -/
def claim_steps_13 : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)], Odd p → 13 ∣ p-1 → NutPrime.marked p 26

/-- Proof: `NutPrime.Cap.tiny`. -/
def claim_order_51 : Prop :=
  NutPrime.marked 3 24

/-- Proof: `NutBlocks.Small.witness`. -/
def claim_array_witness : Prop :=
  NutBlocks.Small.board.Pattern ∧ Nut19.IsNut NutBlocks.Small.board.graph ∧
    Nut19.HasVertexOrbits NutBlocks.Small.board.graph 2 ∧ Nut19.HasEdgeOrbits
    NutBlocks.Small.board.graph 3

/-- Proof: `NutBlocks.PrimeMotion.oneColour`. -/
def claim_prime_circulants : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {E : Type} (C : ZMod p → E)
    {g : Equiv.Perm (ZMod p)}, (¬ ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, g x=a*x+b) →
    (∀ x y, C (g y-g x) = C (y-x)) → ∀ {i j}, i ≠ 0 → j ≠ 0 → C i=C j

/-- Proof: `NutBlocks.Board.primeData`. -/
def claim_internal_rows : Prop :=
  ∀ {I A B : Type} [Fintype I] [Fintype A] [Fintype B] {R : NutBlocks.Board I A B}
    [Nonempty I] [Nonempty A] [Nonempty B] {p : ℕ} [Fact (Nat.Prime p)],
    R.Pattern → Nut19.IsNut R.graph → Odd (Fintype.card (NutBlocks.V I A B)) →
    Fintype.card I = p → Fintype.card A < p → Fintype.card B < p →
    Nat.Coprime (Fintype.card A) (Fintype.card B) →
    ∃ c r s a b, 0<c ∧ c<p ∧ R.Uniform c ∧ R.rev.Uniform c ∧
      NutBlocks.Shape R.shadow r ∧ NutInc.faithful R.shadow ∧
      NutBlocks.Shape R.rev.shadow s ∧ NutInc.faithful R.rev.shadow ∧
      0<a ∧ 0<b ∧ a ∣ p-1 ∧ b ∣ p-1 ∧ R.Load a ∧ R.rev.Load b ∧
      r*s*(a*b) = Fintype.card A*Fintype.card B*(c*c)

/-- Proof: `NutBlocks.Shape.admissible_degree`. -/
def claim_label_tests : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {R : NutInc.Rel X} {r : ℕ},
   NutBlocks.Shape R r → NutInc.faithful R → NutBlocks.admissible (Fintype.card X) r = true

/-- Proof: `NutBlocks.no_pair`. -/
def claim_split_test : Prop :=
  ∀ {m t r s : ℕ}, 0<m → 0<t → m+t=17 → NutBlocks.admissible m r = true →
    NutBlocks.admissible t s = true → ¬ m*t ∣ r*s*44

/-- Proof: `NutPrime.Sharp.lower`. -/
def claim_cell_split : Prop :=
  ∀ {I A B : Type} [Fintype I] [Fintype A] [Fintype B] {D : NutBlocks.Board I A B}
    [Nonempty I] [Nonempty A] [Nonempty B] {p d : ℕ} [Fact (Nat.Prime p)],
    D.Pattern → Nut19.IsNut D.graph → Fintype.card I=p →
    Fintype.card A + Fintype.card B=17 → 17<p → NutPrime.sparse p → NutPrime.within D.graph d →
    (Fintype.card A=13 ∨ Fintype.card B=13) ∧ 26≤d

/-- Proof: `NutBlocks.Board.from_cycle`. -/
def claim_cycle_projection : Prop :=
  ∀ {I A B : Type} {D : NutBlocks.Board I A B} {p : ℕ} [Fact (Nat.Prime p)]
    [Fintype I] [Fintype A], D.Numbering p → Fintype.card A=1 → A → 4<p → D.Load 2 →
    D.Pattern → D.Uniform 1 → D.rev.Uniform 1 → ∀ x b, D.rev.within x b ≤ 2

/-- Proof: `NutPrime.cell_cost`. -/
def claim_cell_degree_check : Prop :=
  ∀ {m t k l r s a b : ℕ}, 0<m → 0<t → m+t=17 → m≤k → k+t≤25 → k*l=m*t →
    Even (m*k) → Even (t*l) → NutBlocks.admissible m r=true → NutBlocks.admissible t s=true →
    k=r*a → l=s*b → (m=1 → a=2 → b≤2) → NutPrime.priced (Nat.lcm a b) (k+t)

/-- Proof: `NutPrime.chart`. -/
def claim_connected_chart : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {p s D : ℕ} [fV : Fintype V],
    Nat.Prime p → Fintype.card V = s*p → 0 < s → 2*(2*D+1)^s < p → 0 < D →
    (∀ Q : V → Prop, (∀ x y, G.Adj x y → Q x → Q y) → ∀ x y, Q x → Q y) →
    (∀ x, (@Finset.filter V (G.Adj x) (fun _ => Classical.propDecidable _)
      (@Finset.univ V fV)).card ≤ D) → ∀ P : G ≃g G, P.toEquiv^p=1 → (∀ x, P x≠x) →
    ∃ f : V → ZMod p, (∀ x, f (P x)=f x+1) ∧
      ∀ g : G ≃g G, ∃ u b : ZMod p, u≠0 ∧ ∀ x, f (g x)=u*f x+b

/-- Proof: `NutPrime.poly_thin`. -/
def claim_regular_exclusion : Prop :=
  ∀ {s p d D : ℕ}, Nat.Prime s → Odd s → Nat.Prime p → Odd p → 2*(2*D+1)^s < p → d≤D →
   ¬(∃ (V : Type) (fV : Fintype V), @Fintype.card V fV = s*p ∧
    ∃ G : SimpleGraph V, (Nonempty V ∧ ∃ z : V → ℝ, (∀ x, z x ≠ 0) ∧ ∀ v : V → ℝ,
      (∀ x, (∑ y ∈ @Finset.univ V fV, @ite ℝ (G.Adj x y)
        (Classical.propDecidable _) (v y) 0) = 0) ↔ ∃ c : ℝ, ∀ x, v x = c * z x) ∧
    (∃ a : V → Fin 2, Function.Surjective a ∧
      ∀ x y, a x = a y ↔ ∃ g : G ≃g G, g x = y) ∧
    (∃ b : G.edgeSet → Fin 3, Function.Surjective b ∧
      ∀ e d, b e = b d ↔ ∃ g : G ≃g G, g.mapEdgeSet e = d) ∧
    (∀ x, (@Finset.filter V (G.Adj x) (fun _ => Classical.propDecidable _)
      (@Finset.univ V fV)).card = d))

/-- Proof: `NutPrime.preserve_orbit`. -/
def claim_small_orbits : Prop :=
  ∀ {X : Type} [Fintype X] (L : Subgroup (Equiv.Perm X)),
    (∀ x y, ∃ g ∈ L, g x = y) → Fintype.card X ≤ 16 → ∀ (a : Equiv.Perm X) (x : X),
    a x=x → a^143=1 → (∀ g ∈ L, a*g*a⁻¹ ∈ L) →
    ∀ y : X, ∃ g ∈ L, g x=x ∧ g y=a y

/-- Proof: `NutPrime.match_normalizer`. -/
def claim_ordered_recovery : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ}, Fintype.card V=17*p →
   Nut19.IsNut G → Nut19.HasVertexOrbits G 2 → Nut19.HasEdgeOrbits G 3 →
   Nat.Prime p → 16^16 < p → ∀ (f : V → ZMod p) (P : Equiv.Perm V),
   (∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y) → P^p=1 → (∀ x, f (P x) = f x + 1) →
   (∀ g : G ≃g G, ∃ u b : ZMod p, u ≠ 0 ∧ ∀ x, f (g x) = u * f x + b) →
   (NutPrime.sparse p ∨ ∀ (g : G ≃g G) (u b : ZMod p), (∀ x, f (g x)=u*f x+b) → u=1 ∨ u= -1) →
   (∀ (g : G ≃g G) (x y : V), G.Adj x y → ∃ (h : G ≃g G) (u : ZMod p),
     u ≠ 0 ∧ h x = g x ∧ h y = g y ∧
     ∀ (a : ZMod p) (z : V), h (P^[a.val] z) = P^[(u*a).val] (h z))

/-- Proof: `NutPrime.recover_cells`. -/
def claim_prescribed_cycles : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ},
   Fintype.card V=17*p → Odd (Fintype.card V) → Nut19.IsNut G → Nut19.HasVertexOrbits G 2 →
   Nat.Prime p → ∀ P : Equiv.Perm V, (∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y) →
   P^p=1 → (∀ x, P x≠x) → (∀ (g : G ≃g G) (x y : V), G.Adj x y → ∃ (h : G ≃g G) (u : ZMod p),
     u ≠ 0 ∧ h x = g x ∧ h y = g y ∧
     ∀ (a : ZMod p) (z : V), h (P^[a.val] z) = P^[(u*a).val] (h z)) → NutBlocks.onGraph G p

/-- Proof: `NutPrime.affine_sizes`. -/
def claim_affine_split : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {p D : ℕ}, Fintype.card V=17*p →
   Nut19.IsNut G → Nut19.HasVertexOrbits G 2 → Nut19.HasEdgeOrbits G 3 →
   Nat.Prime p → 16^16 < p → ∀ (f : V → ZMod p) (P : Equiv.Perm V),
   (∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y) → P^p=1 → (∀ x, f (P x) = f x + 1) →
   (∀ g : G ≃g G, ∃ u b : ZMod p, u ≠ 0 ∧ ∀ x, f (g x) = u * f x + b) →
   (¬4∣p-1 ∧ ¬3∣p-1 ∧ ¬5∣p-1 ∧ ¬7∣p-1) → NutPrime.within G D →
   13 ∣ p-1 ∧ 26≤D ∧ ∃ x y, (¬∃ g : G ≃g G, g x=y) ∧
   NutBlocks.count (fun z => ∃ g : G ≃g G, g x=z)=13*p ∧
   NutBlocks.count (fun z => ∃ g : G ≃g G, g y=z)=4*p

/-- Proof: `NutPrime.affine_prices`. -/
def claim_affine_degree : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {p D : ℕ}, Fintype.card V=17*p →
   Nut19.IsNut G → Nut19.HasVertexOrbits G 2 → Nut19.HasEdgeOrbits G 3 →
   Nat.Prime p → 16^16 < p → ∀ (f : V → ZMod p) (P : Equiv.Perm V),
   (∀ x y, G.Adj (P x) (P y) ↔ G.Adj x y) → P^p=1 → (∀ x, f (P x) = f x + 1) →
   (∀ g : G ≃g G, ∃ u b : ZMod p, u ≠ 0 ∧ ∀ x, f (g x) = u * f x + b) →
   NutPrime.within G D → ((18 ≤ D ∧ 3 ∣ p-1) ∨ (20 ≤ D ∧ (4 ∣ p-1 ∨ 5 ∣ p-1)) ∨
   (24 ≤ D ∧ 7 ∣ p-1) ∨ (26 ≤ D ∧ 13 ∣ p-1))

/-- Proof: `NutPrime.Deck.span_spec`. -/
def claim_slope_order : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ} (R : NutPrime.Deck G p) [Fact (Nat.Prime p)],
   Odd (Fintype.card V) → 2<R.spanSize ∧ R.spanSize ∣ p-1

/-- Proof: `NutPrime.Deck.alternative`. -/
def claim_slope_alternatives : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ} (R : NutPrime.Deck G p) [Fact (Nat.Prime p)],
   ∀ {i : Fin 2} {k : ℕ}, 0<k → (∀ v : R.C.Part i, R.C.into i v.val=k) →
   (k < R.m i ∧ (R.m i=11 → k ∣ 10)) ∨
   ∃ u : ℕ, 0<u ∧ u ∣ R.m i ∧ R.spanSize*u ∣ R.m i*k ∧ R.m i*k ≤ 2*u*u*R.spanSize

/-- Proof: `NutPrime.tariff`. -/
def claim_slope_degree_check : Prop :=
  ∀ {s m t k l : ℕ}, 0<m → 0<t → m+t=17 → m≤k → k+t≤25 → k*l=m*t →
   Even (m*k) → Even (t*l) → 2<s → NutPrime.possible s m k → NutPrime.possible s t l →
   NutPrime.priced s (k+t)

end RefereeStatement
