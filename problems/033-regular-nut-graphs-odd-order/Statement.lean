import NutDegreeSpec
import NutDegreeLaw

/-!
# Problem 033 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `NutDensity.necessary`. -/
def claim_necessary : Prop :=
  ∀ {n d : ℕ}, Odd n → DegreeSpec.existsAt n d → DegreeSpec.arithmetic n d

/-- Proof: `NutDensity.degree_lower`. -/
def claim_minimum_bound : Prop :=
  ∀ {n d : ℕ}, Odd n → DegreeSpec.existsAt n d → 2*n.minFac ≤ d

/-- Proof: `NutDensity.regular_not_diagonal`. -/
def claim_no_diagonal : Prop :=
  ∀ {W : Type} [Fintype W] {G : SimpleGraph W} {d : ℕ},
    Odd (Fintype.card W) → DegreeSpec.nut G → DegreeSpec.vertices G →
    DegreeSpec.allDegree G d → 0 < d →
    ¬ ∃ (I : Type) (label : W → I) (part : W → Fin 2),
      (∀ v w, part v = part w → ∃ f : G ≃g G, f v = w) ∧
      ∀ v w, part v ≠ part w → (G.Adj v w ↔ label v = label w)

/-- Proof: `NutDensity.Grid.construct`. -/
def claim_odd_grid : Prop :=
  ∀ {q r : ℕ}, 3 ≤ q → 3 ≤ r → Odd q → Odd r → DegreeSpec.existsAt (3*(q*r)) 6

/-- Proof: `NutDensity.spectrum`. -/
def claim_through_eight : Prop :=
  ∀ {n d : ℕ}, Odd n → d ≤ 8 →
    (DegreeSpec.existsAt n d ↔ d=6 ∧ ∃ m : ℕ, n=3*m ∧ Odd m ∧ 3 ≤ m ∧ ¬ Nat.Prime m)

/-- Proof: `NutDensity.possible_degrees`. -/
def claim_degree_list : Prop :=
  ∀ d : ℕ, (∃ n, Odd n ∧ DegreeSpec.existsAt n d) ↔
    ∃ h B : ℕ, 3 ≤ h ∧ Odd h ∧ 0 < B ∧ d = 2*h*B

/-- Proof: `NutDensity.prescriptions`. -/
def claim_horizons : Prop :=
  ∀ D : ℕ, DegreeSpec.typical (fun c n =>
    ∀ d ≤ D, DegreeSpec.arithmetic n d ↔ DegreeSpec.atLeast n d (c*(n:ℝ)^2))

/-- Proof: `NutDensity.least_degree`. -/
def claim_least_degree : Prop :=
  DegreeSpec.typical (fun c n => DegreeSpec.atLeast n (2*n.minFac) (c*(n:ℝ)^2) ∧
    ∀ d, DegreeSpec.existsAt n d → 2*n.minFac ≤ d)

/-- Proof: `NutDensity.typical_rich`. -/
def claim_many_degrees : Prop :=
  ∀ k L : ℕ, DegreeSpec.typical (fun c n =>
    ∃ S : Finset ℕ, S.card=k ∧ ∀ d ∈ S, L < d ∧ DegreeSpec.atLeast n d (c*(n:ℝ)^2))

/-- Proof: `NutDensity.simultaneous_degrees`. -/
def claim_simultaneous : Prop :=
  ∀ D k L : ℕ, DegreeSpec.typical (fun c n =>
    DegreeSpec.together D k L n (c*(n:ℝ)^2))

/-- Proof: `NutDensity.subquadratic`. -/
def claim_subquadratic : Prop :=
  ∀ (D k L : ℕ) (f : ℕ → ℕ),
    (∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ n ≥ M, (f n:ℝ) ≤ c*(n:ℝ)^2) →
    DegreeSpec.almost (fun n => DegreeSpec.together D k L n (f n))

/-- Proof: `NutDensity.odd_orders`. -/
def claim_odd_orders : Prop :=
  DegreeSpec.almost (fun n =>
    ∃ (V : Type) (_ : Fintype V), Fintype.card V = n ∧
      ∃ G : SimpleGraph V, DegreeSpec.nut G ∧ DegreeSpec.vertices G ∧ DegreeSpec.edges G)

/-- Proof: `NutDensity.degree_density`. -/
def claim_degree_density : Prop :=
  ∀ {d : ℕ}, 0 < d → Even d →
    DegreeSpec.onOdd (fun n => DegreeSpec.existsAt n d) (1-2*(d.totient:ℝ)/d)

/-- Proof: `NutDensity.minimum_almost`. -/
def claim_least_almost : Prop :=
  DegreeSpec.almost (fun n => DegreeSpec.minimum (2*n.minFac) n)

/-- Proof: `NutDensity.cutoff_tail`. -/
def claim_minimum_tail : Prop :=
  ∀ D : ℕ, 2 ≤ D → DegreeSpec.onOdd (fun n => ¬DegreeSpec.below (2*D) n)
    (2*(D.factorial.totient:ℝ) / D.factorial)

/-- Proof: `NutDensity.cutoff_density`. -/
def claim_minimum_distribution : Prop :=
  ∀ D : ℕ, 2 ≤ D → DegreeSpec.onOdd (DegreeSpec.below (2*D))
    (1-2*(D.factorial.totient:ℝ) / D.factorial)

/-- Proof: `NutDensity.prime_multiples`. -/
def claim_prime_multiples : Prop :=
  ∀ {p : ℕ}, Nat.Prime p → Odd p →
    DegreeSpec.onOdd (fun n => DegreeSpec.minimum (2*p) (p*n))
      (2*((p-1).factorial.totient:ℝ) / (p-1).factorial)

/-- Proof: `NutDensity.seventeen_density`. -/
def claim_seventeen_minimum : Prop :=
  DegreeSpec.onOdd (fun n => DegreeSpec.minimum 34 (17*n)) (384/1001)

/-- Proof: `NutDensity.along_multiples`. -/
def claim_fixed_multiple : Prop :=
  ∀ {h : ℕ}, Odd h → 3 ≤ h → ∀ {B : ℕ}, 0 < B →
    DegreeSpec.typical (fun c n => DegreeSpec.atLeast (h*n) (2*h*B) (c*(↑(h*n):ℝ)^2))

/-- Proof: `NutDensity.seventeen_family`. -/
def claim_seventeen_family : Prop :=
  DegreeSpec.typical (fun c n => DegreeSpec.atLeast (17*n) 34 (c*(↑(17*n):ℝ)^2))

/-- Proof: `NutDensity.pattern_law`. -/
def claim_finite_patterns : Prop :=
  ∀ {J : Type} [Fintype J] (D : ℕ) (a b : J → ℕ), (∀ j, 0 < b j) →
    ∀ test : (J → ℕ → Prop) → Prop,
      DegreeSpec.frequency (fun i => test (DegreeSpec.table DegreeSpec.existsAt D a b i))
        (((@Finset.filter ℕ (fun i =>
          test (DegreeSpec.table DegreeSpec.arithmetic D a b i)) (fun _ => Classical.propDecidable
    _) (Finset.range D.factorial)).card : ℝ) / D.factorial)

/-- Proof: `NutDensity.adjacent_ten`. -/
def claim_consecutive_odds : Prop :=
  DegreeSpec.frequency (fun i =>
    DegreeSpec.below 10 (2*i+1) ∧ DegreeSpec.below 10 (2*i+3)) (2/15)

/-- Proof: `NutDensity.seventeen_count`. -/
def claim_seventeen_count : Prop :=
  ∀ r : ℕ, Odd r → 5 ≤ r → DegreeSpec.atLeast (289*r) 34 (DegreeSpec.formula r)

/-- Proof: `NutDensity.seventeen_square`. -/
def claim_seventeen_square : Prop :=
  ∀ r : ℕ, Odd r → 5 ≤ r → DegreeSpec.atLeast (289*r) 34 ((r:ℝ)^2/40)

/-- Proof: `NutDensity.order_1445`. -/
def claim_order_1445 : Prop :=
  DegreeSpec.atLeast 1445 34 3

/-- Proof: `NutDensity.large_primes`. -/
def claim_prime_supply : Prop :=
  ∀ (q L : ℕ) [NeZero q] (A : ℝ), ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p ∧ L < p ∧ q ∣ p-1) ∧ A < ∑ p ∈ S, (p:ℝ)⁻¹

/-- Proof: `NutDensity.exact_choices`. -/
def claim_slope_count : Prop :=
  ∀ r : ℕ, Odd r → ((DegreeSpec.pairs r).card : ℝ) = DegreeSpec.formula r

/-- Proof: `NutDensity.lower_choices`. -/
def claim_slope_bound : Prop :=
  ∀ r : ℕ, Odd r → ((r:ℝ)-1)*(r-3)/12 ≤ ((DegreeSpec.pairs r).card : ℝ)

/-- Proof: `NutDensity.usable_choices`. -/
def claim_fortieth : Prop :=
  ∀ r : ℕ, Odd r → 5 ≤ r → (r:ℝ)^2/40 ≤ ((DegreeSpec.pairs r).card : ℝ)

/-- Proof: `NutDensity.counted`. -/
def claim_two_coordinates : Prop :=
  ∀ {h q r : ℕ}, 5 ≤ h → Odd h → Nat.Prime q → h-1 ∣ q-1 → Odd r → 5 ≤ r →
    DegreeSpec.atLeast (h*q*r) (2*h) (DegreeSpec.formula r)

/-- Proof: `NutDensity.abundance`. -/
def claim_lower_unlifted : Prop :=
  ∀ {h q r : ℕ}, 5 ≤ h → Odd h → Nat.Prime q → h-1 ∣ q-1 → Odd r → 5 ≤ r →
    DegreeSpec.atLeast (h*q*r) (2*h) ((r:ℝ)^2/40)

/-- Proof: `NutDensity.Lift.counted`. -/
def claim_three_coordinates : Prop :=
  ∀ {h B q w r : ℕ}, 3 ≤ h → Odd h → 0 < B → Nat.Prime q → Nat.Prime w →
    h < q → 8*B^2 < w → h-1 ∣ q-1 → B ∣ w-1 → Nat.Coprime q (r*w) →
    Nat.Coprime w r → Odd r → 5 ≤ r → DegreeSpec.atLeast (h*q*w*r) (2*h*B) (DegreeSpec.formula r)

/-- Proof: `NutDensity.Lift.abundance`. -/
def claim_lower_lifted : Prop :=
  ∀ {h B q w r : ℕ}, 3 ≤ h → Odd h → 0 < B → Nat.Prime q → Nat.Prime w →
    h < q → 8*B^2 < w → h-1 ∣ q-1 → B ∣ w-1 → Nat.Coprime q (r*w) →
    Nat.Coprime w r → Odd r → 5 ≤ r → DegreeSpec.atLeast (h*q*w*r) (2*h*B) ((r:ℝ)^2/40)

/-- Proof: `NutDensity.frame`. -/
def claim_label_block : Prop :=
  ∀ {p x : ℕ} [Fact p.Prime], 0 < x → Even x → x ∣ p-1 → Nonempty (NutDensity.Frame p x)

/-- Proof: `NutDensity.Lift.make_cosets`. -/
def claim_field_steps : Prop :=
  ∀ {w B : ℕ} [Fact w.Prime], 0 < B → 8*B^2 < w → B ∣ w-1 →
    Nonempty (NutDensity.Lift.Cosets w B)

/-- Proof: `NutDensity.exact_test`. -/
def claim_test_two : Prop :=
  ∀ {q r x : ℕ} [NeZero q] [NeZero r] (F : NutDensity.Frame q x)
    (P : NutDensity.Slopes r) [Fact q.Prime], Odd q → Odd r → 3 ≤ x →
      (DegreeSpec.nut (NutDensity.net F P) ↔ DegreeSpec.permitted r P.t P.b)

/-- Proof: `NutDensity.realized_frame`. -/
def claim_witness_two : Prop :=
  ∀ {q r x : ℕ} [NeZero q] [NeZero r] (F : NutDensity.Frame q x)
    (P : NutDensity.Slopes r) [Fact q.Prime], Odd q → Odd r → Even x → 3 ≤ x →
      DegreeSpec.permitted r P.t P.b → DegreeSpec.valid (NutDensity.net F P) (2*(x+1))

/-- Proof: `NutDensity.rigid`. -/
def claim_recover_two : Prop :=
  ∀ {q r x : ℕ} [NeZero q] [NeZero r] {F : NutDensity.Frame q x}
    {P Q : NutDensity.Slopes r} [Fact q.Prime], 3 ≤ x → Odd r →
    DegreeSpec.nut (NutDensity.net F P) → (NutDensity.net F P ≃g NutDensity.net F Q) → P=Q

/-- Proof: `NutDensity.Lift.exact_test`. -/
def claim_test_three : Prop :=
  ∀ {q r w x B : ℕ} [NeZero q] [NeZero r] [NeZero w] (F : NutDensity.Frame q x) (C :
    NutDensity.Lift.Cosets w B) (P : NutDensity.Slopes r)
    [Fact q.Prime] [Fact w.Prime], NutDensity.Lift.Bounds q r w x B →
      (DegreeSpec.nut (NutDensity.Lift.graph F C P) ↔ DegreeSpec.permitted r P.t P.b)

/-- Proof: `NutDensity.Lift.realized`. -/
def claim_witness_three : Prop :=
  ∀ {q r w x B : ℕ} [NeZero q] [NeZero r] [Fact w.Prime] (F : NutDensity.Frame q x) (C :
    NutDensity.Lift.Cosets w B) (P : NutDensity.Slopes r)
    [Fact q.Prime], NutDensity.Lift.Bounds q r w x B →
      DegreeSpec.permitted r P.t P.b → DegreeSpec.valid (NutDensity.Lift.graph F C P) (2*(x+1)*B)

/-- Proof: `NutDensity.Lift.rigid`. -/
def claim_recover_three : Prop :=
  ∀ {r w q x B : ℕ} [NeZero r] [NeZero q] [NeZero w] [Fact q.Prime]
    {F : NutDensity.Frame q x} {C : NutDensity.Lift.Cosets w B} {P Q : NutDensity.Slopes r},
    NutDensity.Lift.Bounds q r w x B → 5 ≤ r → DegreeSpec.nut (NutDensity.Lift.graph F C P) →
    (NutDensity.Lift.graph F C P ≃g NutDensity.Lift.graph F C Q) → P=Q

end RefereeStatement
