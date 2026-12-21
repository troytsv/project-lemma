import Physical

/-!
# Problem 029 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `NutInc.order2839`. -/
def claim_order_2839 : Prop :=
  ∃ (X : Type) (fin : Fintype X), @Fintype.card X fin = 2839 ∧ ∃ G : SimpleGraph X, (Nonempty X ∧ ∃
    v : X → ℝ, (∀ a, v a ≠ 0) ∧
    ∀ f : X → ℝ, (∀ a, (∑ b ∈ @Finset.univ X fin, @ite ℝ (G.Adj a b)
      (Classical.propDecidable _) (f b) 0) = 0) ↔ ∃ t : ℝ, ∀ a, f a = t * v a) ∧
  (∃ p : X → Fin 2, Function.Surjective p ∧ ∀ x y,
      p x = p y ↔ ∃ σ : G ≃g G, σ x = y) ∧
  (∃ q : G.edgeSet → Fin 3, Function.Surjective q ∧ ∀ e d,
      q e = q d ↔ ∃ σ : G ≃g G, σ.mapEdgeSet e = d)

/-- Proof: `NutInc.Target.physical`. -/
def claim_target_incidence : Prop :=
  (∀ i j : Fin 17, ∀ a b : Fin 3 × Fin 3 × NutInc.Pair 6, NutInc.Target.G.Adj (.inl (i,a)) (.inl
    (j,b)) ↔ i ≠ j ∧ a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ ¬∃ x, x∈a.2.2.val ∧ x∈b.2.2.val) ∧ (∀ p q :
    NutInc.Pair 17, ∀ c d : Fin 4, NutInc.Target.G.Adj (.inr (p,c)) (.inr (q,d)) ↔ (p ≠ q ∧ ∃ x,
    x∈p.val ∧ x∈q.val) ∧ c ≠ d) ∧ (∀ i a p b, NutInc.Target.G.Adj (.inl (i,a)) (.inr (p,b)) ↔ i ∈
    p.val)

/-- Proof: `NutInc.Target.correct`. -/
def claim_target_result : Prop :=
  Fintype.card NutInc.Target.W = 2839 ∧ Nut19.IsNut NutInc.Target.G ∧ Nut19.HasVertexOrbits
    NutInc.Target.G 2 ∧ Nut19.HasEdgeOrbits NutInc.Target.G 3 ∧ ¬ NutInc.CommonGrid NutInc.Target.G

/-- Proof: `NutInc.Target.kernel`. -/
def claim_target_real_kernel : Prop :=
  ∀ f : NutInc.Target.W → ℝ, Nut19.InAdjKernel NutInc.Target.G f ↔ ∃ c : ℝ, (∀ i a, f (.inl (i,a)) =
    -c) ∧ (∀ p b, f (.inr (p,b)) = 3*c)

/-- Proof: `NutInc.Target.degrees`. -/
def claim_target_degrees : Prop :=
  (∀ i a, NutInc.degree NutInc.Target.G (.inl (i,a)) = 256) ∧ (∀ p b, NutInc.degree NutInc.Target.G
    (.inr (p,b)) = 360)

/-- Proof: `NutInc.construction`. -/
def claim_point_pair : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) [Nonempty A] [Nonempty B] (_hn : 5 ≤ n) (_F : NutInc.Good R r) (_H : NutInc.Good
    S s), 2*(Fintype.card A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s → ((n:ℝ)-1)*(r+Fintype.card
    B) ≠ 2*Fintype.card A + NutInc.Rule.val d n*s → Nut19.ExistsNutOfOrder (n*Fintype.card A +
    Nat.choose n 2*Fintype.card B)

/-- Proof: `NutInc.nut`. -/
def claim_point_pair_kernel : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] (d : NutInc.Rule) {R : A → A → Prop} {S : B → B →
    Prop} {r s : ℝ} [Nonempty A] [Nonempty B] (_hn : 5 ≤ n) (F : NutInc.Good R r) (H : NutInc.Good S
    s), 2*(Fintype.card A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s → Nut19.IsNut (NutInc.graph d
    n F H)

/-- Proof: `NutInc.Rigid.full`. -/
def claim_point_pair_all_symmetries : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ}
    [Nonempty A] [Nonempty B] (d : NutInc.Rule) (_hn : 5 ≤ n) (F : NutInc.Good R r) (H : NutInc.Good
    S s), ((n:ℝ)-1)*(r+Fintype.card B) ≠ 2*Fintype.card A + NutInc.Rule.val d n*s → ∀ f : NutInc.Aut
    d n F H, ∃! z : Equiv.Perm (Fin n) × {u : Equiv.Perm A // NutInc.preserves R u} × {v :
    Equiv.Perm B // NutInc.preserves S v}, ∀ x, f x = NutInc.iso d F H z.1 z.2.1.val z.2.2.val
    z.2.1.property z.2.2.property x

/-- Proof: `NutInc.grid_dvd`. -/
def claim_common_grid_divisor : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) [Nonempty A] [Nonempty B] (_hn : 5 ≤ n) (F : NutInc.Good R r) (H : NutInc.Good S
    s), ((n:ℝ)-1)*(r+Fintype.card B) ≠ 2*Fintype.card A + NutInc.Rule.val d n*s → NutInc.CommonGrid
    (NutInc.graph d n F H) → Nat.choose n 2 ∣ n*Fintype.card A

/-- Proof: `NutInc.tableOutside`. -/
def claim_point_pair_catalogue : Prop :=
  ∀ n ∈ ([2839, 6103, 12631, 16711, 27319, 28339, 30379, 34459, 37519, 45679, 57103, 58939, 59953,
    59959, 60163, 62203, 66691, 77299, 79741, 94901, 112183, 116059, 120751, 127891, 129091, 129931,
    143119] : List ℕ), NutInc.Outside n

/-- Proof: `NutInc.packProduct`. -/
def claim_size_product : Prop :=
  ∀ d h : ℕ, NutInc.pack d h = ∏ j ∈ Finset.range h, (d+j+1)

/-- Proof: `NutInc.familyOutside`. -/
def claim_interval_products : Prop :=
  ∀ h : ℕ, 1 ≤ h → NutInc.Outside (17*(135+8* NutInc.pack (3*h) h))

/-- Proof: `NutInc.unbounded17`. -/
def claim_unbounded_odd : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, m < k ∧ Odd k ∧ Nut19.ExistsNutOfOrder (17*k)

/-- Proof: `NutInc.twoBranches`. -/
def claim_two_binary_branches : Prop :=
  ∀ b : ℕ, let k := 2^(b+1); NutInc.Outside (17*(45*(k+1)+8*k^2)) ∧ NutInc.Outside
    (17*(15*(k+1)+8*k^2))

/-- Proof: `NutInc.binaryReal`. -/
def claim_binary_label : Prop :=
  ∀ a : ℕ, NutInc.realizes ((2^(a+1))^2) ((2:ℝ)^(a+1)*(2^(a+1)+1)/2)

/-- Proof: `NutInc.Lines.good`. -/
def claim_disjoint_binary_lines : Prop :=
  NutInc.Good NutInc.Lines.far 112

/-- Proof: `NutInc.cycles`. -/
def claim_odd_cycles : Prop :=
  ∀ c ∈ ([107,227,359,389,479,983,1499,6599] : List ℕ), ∀ n : ℕ, 3 ≤ n → Odd n →
    Nut19.ExistsNutOfOrder (c*n)

/-- Proof: `NutInc.Diag.diagonal`. -/
def claim_diagonal_cases : Prop :=
  ∀ n ∈ ([24289, 25483, 38413, 53821, 62809, 64963, 69689, 71977, 79993, 81493, 84001, 92263, 98029,
    105181, 108733, 114181, 114223, 133249, 137281, 137789, 139651, 140513] : List ℕ),
    Nut19.ExistsNutOfOrder n

/-- Proof: `NutInc.Diag.make`. -/
def claim_diagonal_criterion : Prop :=
  ∀ {n : ℕ} [NeZero n] {D E : NutInc.Rel (ZMod n)} {d e : ℝ} {A B : Type} [Fintype A] [Fintype B] {R
    : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (_C : NutInc.Diag.Base D E d e) (_F : NutInc.Good R
    r) (_H : NutInc.Good S s) (_t : NutInc.Diag.clear E S) [Nonempty A] [Nonempty B] , Odd n →
    d*e*r*s = Fintype.card A * (Fintype.card B:ℝ) → d*r + Fintype.card B ≠ e*s + Fintype.card A →
    Nut19.ExistsNutOfOrder (n*(Fintype.card A+Fintype.card B))

/-- Proof: `NutInc.Quad.ct`. -/
def claim_incidence_square : Prop :=
  ∀ x : Fin 85 → ℝ, ∀ i, NutInc.Quad.C (NutInc.Quad.T x) i = (∑ j, x j) + 15*x i + 3* NutInc.Quad.A
    x i

/-- Proof: `NutInc.Quad.tc`. -/
def claim_incidence_dual : Prop :=
  ∀ y : Fin 136 → ℝ, ∀ j, NutInc.Quad.T (NutInc.Quad.C y) j = 10*y j + 2* NutInc.Quad.B y j

/-- Proof: `NutInc.Quad.ac`. -/
def claim_incidence_intertwiner : Prop :=
  ∀ y : Fin 136 → ℝ, ∀ i, NutInc.Quad.A (NutInc.Quad.C y) i = 3* NutInc.Quad.C y i + 2*(∑ j,y j)

/-- Proof: `NutInc.Quad.make`. -/
def claim_quadrangle : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (_F :
    NutInc.Good R r) (_H : NutInc.Good S s) [Nonempty A] [Nonempty B] , 160*(Fintype.card
    A:ℝ)*Fintype.card B = 1500*r*s → (¬136 ∣ 85*Fintype.card A) → NutInc.Outside (85*Fintype.card
    A+136*Fintype.card B)

/-- Proof: `NutInc.Quad.many`. -/
def claim_quadrangle_family : Prop :=
  ∀ h : ℕ, 1 ≤ h → NutInc.Outside (85*975 + 136*(2* NutInc.pack (13*h) h))

/-- Proof: `NutInc.Quad.beyond86683`. -/
def claim_order_86683 : Prop :=
  NutInc.Outside 86683

/-- Proof: `NutInc.Bundle.complete`. -/
def claim_coupled_block_criterion : Prop :=
  ∀ {I A B : Type} [Fintype I] [Fintype A] [Fintype B] {R : NutInc.Rel (I × A)} {S : NutInc.Rel B}
    {r s : ℝ} (C : NutInc.Bundle.Blocks R r) (H : NutInc.Good S s) (t : ∀ b, ¬S b b) [Nonempty I]
    [Nonempty A] [Nonempty B] , r*s = Fintype.card A * (Fintype.card B:ℝ) → r + Fintype.card B ≠ s +
    Fintype.card A → Nut19.IsNut (NutInc.Bundle.graph C H t) ∧ Nut19.HasVertexOrbits
    (NutInc.Bundle.graph C H t) 2 ∧ Nut19.HasEdgeOrbits (NutInc.Bundle.graph C H t) 3

/-- Proof: `NutInc.Bundle.beyond119467`. -/
def claim_order_119467 : Prop :=
  NutInc.Beyond 119467

/-- Proof: `NutInc.different29`. -/
def claim_outside_product_layout : Prop :=
  ∀ n ∈ ([2839, 6103, 12631, 16711, 27319, 28339, 30379, 34459, 37519, 45679, 57103, 58939, 59953,
    59959, 60163, 62203, 66691, 77299, 79741, 86683, 94901, 112183, 116059, 119467, 120751, 127891,
    129091, 129931, 143119] : List ℕ), ∃ (X : Type) (fin : Fintype X), @Fintype.card X fin = n ∧ ∃ G
    : SimpleGraph X, @Nut19.IsNut X fin G ∧ Nut19.HasVertexOrbits G 2 ∧ Nut19.HasEdgeOrbits G 3 ∧ ¬
    @ NutInc.ProductLayout X fin G

/-- Proof: `NutInc.newOrders`. -/
def claim_remaining_orders : Prop :=
  ∀ n ∈ ([2839, 6103, 12631, 16711, 24289, 25483, 27319, 28339, 30379, 34459, 37519, 38413, 45679,
    53821, 57103, 58939, 59953, 59959, 60163, 62203, 62809, 64963, 66691, 69689, 71977, 77299,
    79741, 79993, 81493, 84001, 86683, 92263, 94901, 98029, 105181, 108733, 112183, 114181, 114223,
    116059, 119467, 120751, 127891, 129091, 129931, 133249, 137281, 137789, 139651, 140513, 143119]
    : List ℕ), Nut19.ExistsNutOfOrder n

/-- Proof: `NutInc.entireTable`. -/
def claim_literal_table_five : Prop :=
  ∀ n ∈ ([2839, 4313, 5377, 6103, 9101, 9557, 11153, 11761, 12631, 16711, 23237, 24289, 25483,
    27319, 28339, 30379, 34459, 37519, 38413, 42617, 45581, 45679, 53821, 57103, 58939, 59953,
    59959, 60163, 62203, 62809, 64963, 66691, 69521, 69689, 71977, 72257, 77299, 79741, 79993,
    81377, 81493, 84001, 86683, 92263, 94901, 98029, 105181, 108733, 110333, 112183, 114181, 114223,
    114817, 116059, 119467, 120751, 127891, 129091, 129931, 133249, 137281, 137789, 139651, 140513,
    143119, 145217] : List ℕ), ∃ (X : Type) (fin : Fintype X), @Fintype.card X fin = n ∧ ∃ G :
    SimpleGraph X, (Nonempty X ∧ ∃ v : X → ℝ, (∀ a, v a ≠ 0) ∧
    ∀ f : X → ℝ, (∀ a, (∑ b ∈ @Finset.univ X fin, @ite ℝ (G.Adj a b)
      (Classical.propDecidable _) (f b) 0) = 0) ↔ ∃ t : ℝ, ∀ a, f a = t * v a) ∧
  (∃ p : X → Fin 2, Function.Surjective p ∧ ∀ x y,
      p x = p y ↔ ∃ σ : G ≃g G, σ x = y) ∧
  (∃ q : G.edgeSet → Fin 3, Function.Surjective q ∧ ∀ e d,
      q e = q d ↔ ∃ σ : G ≃g G, σ.mapEdgeSet e = d)

/-- Proof: `NutInc.census`. -/
def claim_exact_partition : Prop :=
  NutInc.table5.Nodup ∧ NutInc.table5.length = 66 ∧ Nut19.publishedOrders.length = 15 ∧
    NutInc.here51.length = 51 ∧ NutInc.Diag.additions.length = 22 ∧ NutInc.outside29.length = 29 ∧
    NutInc.table5.filter (fun n => decide (n ∈ Nut19.publishedOrders)) = Nut19.publishedOrders ∧
    NutInc.table5.filter (fun n => decide (n ∉ Nut19.publishedOrders)) = NutInc.here51 ∧
    NutInc.here51.filter (fun n => decide (n ∈ NutInc.Diag.additions)) = NutInc.Diag.additions ∧
    NutInc.here51.filter (fun n => decide (n ∉ NutInc.Diag.additions)) = NutInc.outside29 ∧
    NutInc.outside29.filter (fun n => decide (n ≠ 86683 ∧ n ≠ 119467)) = NutInc.orders

/-- Proof: `NutInc.pointPair`. -/
def claim_balance_suffices : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) [Nonempty A] [Nonempty B] (_hn : 5 ≤ n) (F : NutInc.Good R r) (H : NutInc.Good S
    s), 2*(Fintype.card A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s → Nut19.IsNut (NutInc.graph d
    n F H) ∧ Nut19.HasVertexOrbits (NutInc.graph d n F H) 2 ∧ Nut19.HasEdgeOrbits (NutInc.graph d n
    F H) 3

/-- Proof: `NutInc.allSymmetries`. -/
def claim_all_symmetries_from_balance : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) [Nonempty A] [Nonempty B] (_hn : 5 ≤ n) (F : NutInc.Good R r) (H : NutInc.Good S
    s), 2*(Fintype.card A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s → ∀ f : NutInc.Aut d n F H, ∃!
    z : Equiv.Perm (Fin n) × {u : Equiv.Perm A // NutInc.preserves R u} × {v : Equiv.Perm B //
    NutInc.preserves S v}, ∀ x, f x = NutInc.iso d F H z.1 z.2.1.val z.2.2.val z.2.1.property
    z.2.2.property x

/-- Proof: `NutInc.Boundary.bound`. -/
def claim_four_points_fail : Prop :=
  Fintype.card NutInc.Boundary.W = 16 ∧ NutInc.balanced .meet (Fin 1) (Fin 2) 4 1 1 ∧
    NutInc.distinct .meet (Fin 1) (Fin 2) 4 1 1 ∧ ¬Nut19.IsNut (NutInc.graph .meet 4
    (NutInc.diagGood (Fin 1)) NutInc.Boundary.two)

/-- Proof: `NutInc.matched`. -/
def claim_same_halves : Prop :=
  ∀ {n : ℕ} {Z : Type} [Fintype Z] {R : Z → Z → Prop} {z : ℝ} [Nonempty Z] (d : NutInc.Rule), 5 ≤ n
    → NutInc.Good R z → NutInc.Rule.val d n*z = (n:ℝ)*Fintype.card Z → NutInc.Matched
    (2*n*Nat.choose n 2*Fintype.card Z) (4*Nat.choose n 2*Fintype.card Z)

/-- Proof: `NutInc.matched180`. -/
def claim_regular_180 : Prop :=
  ∃ (W U : Type) (fin : Fintype W) (G : SimpleGraph W) (e : (U ⊕ U) ≃ W), @Fintype.card W fin = 180
    ∧ @Nut19.IsNut W fin G ∧ Nut19.HasVertexOrbits G 2 ∧ Nut19.HasEdgeOrbits G 3 ∧ (∀ x,
    @NutInc.degree W fin G x = 60) ∧ (∀ a b, G.Adj (e (.inl a)) (e (.inl b)) ↔ G.Adj (e (.inr a)) (e
    (.inr b))) ∧ (∀ a b, ¬∃ p : G ≃g G, p (e (.inl a)) = e (.inr b))

/-- Proof: `NutInc.regularFamily`. -/
def claim_regular_uniform : Prop :=
  ∀ v h : ℕ, 5 ≤ v → 1 ≤ h → let t := NutInc.pack (v*h) ((v-4)*h); ∃ (W U : Type) (fin : Fintype W)
    (G : SimpleGraph W) (e : (U ⊕ U) ≃ W), @Fintype.card W fin = 2*v*Nat.choose v 2*t ∧ @Nut19.IsNut
    W fin G ∧ Nut19.HasVertexOrbits G 2 ∧ Nut19.HasEdgeOrbits G 3 ∧ (∀ x, @NutInc.degree W fin G x =
    (↑(4*Nat.choose v 2*t) : ℝ)) ∧ (∀ a b, G.Adj (e (.inl a)) (e (.inl b)) ↔ G.Adj (e (.inr a)) (e
    (.inr b))) ∧ (∀ a b, ¬∃ p : G ≃g G, p (e (.inl a)) = e (.inr b))

/-- Proof: `NutInc.noExchange`. -/
def claim_no_side_exchange : Prop :=
  ∀ {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Nonempty Y] (G : SimpleGraph
    ((I × X) ⊕ (J × Y))), Nut19.IsNut G → ∀ z, Nut19.InAdjKernel G z → (∀ u, z (.inl u) < 0) → (∀ v,
    0 < z (.inr v)) → Fintype.card I < Fintype.card J → (∀ i a b v, G.Adj (.inl (i,a)) (.inr v) ↔
    G.Adj (.inl (i,b)) (.inr v)) → (∀ p q a b, (∀ u, G.Adj (.inl u) (.inr (p,a)) ↔ G.Adj (.inl u)
    (.inr (q,b))) → p=q) → ∀ (f : G ≃g G) x, NutInc.sideOf (f x) = NutInc.sideOf x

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

/-- Proof: `NutInc.Scheme.necessary`. -/
def claim_orbital_necessary : Prop :=
  ∀ {W : Type} [Fintype W] (G : SimpleGraph W), Nut19.HasVertexOrbits G 2 → NutInc.Scheme.Presents G
    → NutInc.ProductLayout G

/-- Proof: `NutInc.Scheme.notOrbital29`. -/
def claim_beyond_orbital : Prop :=
  ∀ n ∈ ([2839, 6103, 12631, 16711, 27319, 28339, 30379, 34459, 37519, 45679, 57103, 58939, 59953,
    59959, 60163, 62203, 66691, 77299, 79741, 86683, 94901, 112183, 116059, 119467, 120751, 127891,
    129091, 129931, 143119] : List ℕ), ∃ (X : Type) (fin : Fintype X), @Fintype.card X fin = n ∧ ∃ G
    : SimpleGraph X, @Nut19.IsNut X fin G ∧ Nut19.HasVertexOrbits G 2 ∧ Nut19.HasEdgeOrbits G 3 ∧ ¬
    NutInc.Scheme.Presents G

/-- Proof: `NutInc.Scheme.target`. -/
def claim_target_nonpresentation : Prop :=
  ¬ NutInc.Scheme.Presents NutInc.Target.G

/-- Proof: `NutInc.kernelTest`. -/
def claim_kernel_balance_iff : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] (d : NutInc.Rule) {R : A → A → Prop} {S : B → B →
    Prop} {r s : ℝ} [Nonempty A] [Nonempty B] (_hn : 5 ≤ n) (F : NutInc.Good R r) (H : NutInc.Good S
    s), (∃ f, Nut19.InAdjKernel (NutInc.graph d n F H) f ∧ ∃ w, f w ≠ 0) ↔ 2*(Fintype.card
    A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s

/-- Proof: `NutInc.Article.physical`. -/
def claim_all_adjacencies : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) (F : NutInc.Good R r) (H : NutInc.Good S s) , (∀ (i j : Fin n) (a b : A),
    (NutInc.graph d n F H).Adj (.inl (i,a)) (.inl (j,b)) ↔ i ≠ j ∧ R a b) ∧
  (∀ (p q : NutInc.Pair n) (u v : B), (NutInc.graph d n F H).Adj (.inr (p,u)) (.inr (q,v)) ↔
   (match d with | .meet => p ≠ q ∧ ∃ i, i ∈ p.val ∧ i ∈ q.val | .disj => ¬∃ i, i ∈ p.val ∧ i ∈
    q.val) ∧ S u v) ∧
  (∀ i a p b, (NutInc.graph d n F H).Adj (.inl (i,a)) (.inr (p,b)) ↔ i ∈ p.val)

/-- Proof: `NutInc.Article.sizes`. -/
def claim_order_and_degrees : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) (F : NutInc.Good R r) (H : NutInc.Good S s) (_hn : 5 ≤ n), Fintype.card (NutInc.V
    n A B) = n * Fintype.card A + Nat.choose n 2 * Fintype.card B ∧
  (∀ i a, NutInc.degree (NutInc.graph d n F H) (.inl (i,a)) = ((n:ℝ)-1)*(r+Fintype.card B)) ∧
  (∀ p b, NutInc.degree (NutInc.graph d n F H) (.inr (p,b)) = 2*Fintype.card A + d.val n*s)

/-- Proof: `NutInc.Article.exactProfile`. -/
def claim_exact_profile : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) (F : NutInc.Good R r) (H : NutInc.Good S s) [Nonempty A] [Nonempty B] (_hn : 5 ≤
    n), 2*(Fintype.card A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s → ∀ f : NutInc.V n A B → ℝ,
    Nut19.InAdjKernel (NutInc.graph d n F H) f ↔
  ∃ c : ℝ, (∀ i a, f (.inl (i,a)) = -c * Fintype.card B) ∧ (∀ p b, f (.inr (p,b)) = c*r)

/-- Proof: `NutInc.Article.divisor`. -/
def claim_balanced_divisor : Prop :=
  ∀ {n : ℕ} {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (d
    : NutInc.Rule) (F : NutInc.Good R r) (H : NutInc.Good S s) [Nonempty A] [Nonempty B] (_hn : 5 ≤
    n), 2*(Fintype.card A:ℝ)*Fintype.card B = NutInc.Rule.val d n*r*s → NutInc.Scheme.Presents
    (NutInc.graph d n F H) → Nat.choose n 2 ∣ n * Fintype.card A

/-- Proof: `NutInc.Quad.liftFlags`. -/
def claim_flag_graph : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] {R : A → A → Prop} {S : B → B → Prop} {r s : ℝ} (F :
    NutInc.Good R r) (H : NutInc.Good S s) [Nonempty A] [Nonempty B] , 160*(Fintype.card
    A:ℝ)*Fintype.card B = 1500*r*s → Nut19.IsNut (NutInc.Quad.graph F H) ∧ Nut19.HasVertexOrbits
    (NutInc.Quad.graph F H) 2 ∧ Nut19.HasEdgeOrbits (NutInc.Quad.graph F H) 3

/-- Proof: `NutInc.Article.orbitalDivisor`. -/
def claim_orbital_divisor : Prop :=
  ∀ {P Q B : Type} [Fintype P] [Fintype Q] [Fintype B] [Nonempty Q] [Nonempty B] (G : SimpleGraph (P
    ⊕ (Q × B))),
  (∀ f : G ≃g G, ∀ x, NutInc.sideOf (f x) = NutInc.sideOf x) →
  (∀ q t : Q, ∀ b c : B, (∀ i : P, G.Adj (.inl i) (.inr (q,b)) ↔ G.Adj (.inl i) (.inr (t,c))) → q =
    t) →
  NutInc.Scheme.Presents G → Fintype.card Q ∣ Fintype.card P

end RefereeStatement
