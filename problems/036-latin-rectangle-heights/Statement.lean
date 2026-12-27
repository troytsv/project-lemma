import PhysicalControl
import LimitControl
import LimitTracks
import MedianLimit
import StripWitness

/-!
# Problem 036 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `LatinGrid.literal_pair`. -/
def claim_literal_pair : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ j l x y : ℕ, x < m → y < m →
        (Finset.filter (fun p : ℕ × ℕ =>
          (p.1 + j*p.2)%m = x ∧ (p.1 + l*p.2)%m = y)
          (Finset.product (Finset.range m) (Finset.range m))).card =
          let d := Nat.gcd m ((j:ℤ)-l).natAbs
          if x%d = y%d then d else 0

/-- Proof: `LatinGrid.pair_law`. -/
def claim_pair_law : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ j l x y : ZMod m,
          (Finset.univ.filter (fun p : ZMod m × ZMod m =>
            p.1 + j*p.2 = x ∧ p.1 + l*p.2 = y)).card =
            let d := Nat.gcd (j-l).val m
            if x.val%d = y.val%d then d else 0

/-- Proof: `LatinGrid.dev_bound`. -/
def claim_dev_bound : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ {S : Finset (ZMod m)}, LatinGrid.TwoBands S →
         ∀ {d r : ℕ}, d ∣ m → r < d →
         |∑ x ∈ Finset.univ.filter (fun x : ZMod m => x.val%d = r),
         ((if x ∈ S then (1:ℚ) else 0) - (S.card:ℚ)/m)| ≤ 2

/-- Proof: `LatinGrid.dev_energy`. -/
def claim_dev_energy : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ {S : Finset (ZMod m)}, LatinGrid.TwoBands S →
          ∀ {d : ℕ}, d ∣ m →
          (∑ r ∈ Finset.range d, (∑ x ∈ Finset.univ.filter
           (fun x : ZMod m => x.val%d = r),
            ((if x ∈ S then (1:ℚ) else 0) - (S.card:ℚ)/m))^2) ≤ d

/-- Proof: `LatinGrid.lag_count`. -/
def claim_lag_count : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ j : ZMod m, ∀ {d : ℕ}, d ∣ m →
          (Finset.univ.filter (fun l : ZMod m => Nat.gcd (j-l).val m = d)).card
          = Nat.totient (m/d)

/-- Proof: `LatinGrid.ratio_le`. -/
def claim_ratio_le : Prop :=
  ∀ {m : ℕ} [NeZero m], (m:ℚ)/m.totient ≤ 2*(∑ d ∈ m.divisors, (1:ℚ)/d)

/-- Proof: `LatinGrid.mean_score`. -/
def claim_mean_score : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ), ∀ {α : Type} [Fintype α]
    [Nonempty α] (V : α → ZMod m),
        (∑ p : ZMod m × α, ∑ j, c j *
         (if p.1 + j * V p.2 ∈ S j then (1:ℚ) else 0))/Fintype.card (ZMod m × α)
         = ∑ j, c j * (((S j).card : ℚ) / m)

/-- Proof: `LatinGrid.all_slopes`. -/
def claim_all_slopes : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ), (∀ i, ∃ a b d e : ℕ, a ≤
    b ∧ b ≤ d ∧ d ≤ e ∧ e ≤ m ∧ S i = (Finset.univ.filter (fun x : ZMod m => a ≤ x.val ∧ x.val < b))
    ∪ (Finset.univ.filter (fun x : ZMod m => d ≤ x.val ∧ x.val < e))) → (∑ p : ZMod m × ZMod m, (∑
    i, c i * ((if p.1 + i*p.2 ∈ S i then (1:ℚ) else 0) - ((S i).card:ℚ)/m))^2)/(m:ℚ)^2 ≤ (∑ d ∈
    m.divisors, (1:ℚ)/d) * ∑ i, c i ^ 2

/-- Proof: `LatinGrid.unrestricted`. -/
def claim_unrestricted : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ), (∀ i, ∃ a b d e : ℕ, a ≤
    b ∧ b ≤ d ∧ d ≤ e ∧ e ≤ m ∧ S i = (Finset.univ.filter (fun x : ZMod m => a ≤ x.val ∧ x.val < b))
    ∪ (Finset.univ.filter (fun x : ZMod m => d ≤ x.val ∧ x.val < e))) → let f : ZMod m × ZMod m → ℚ
    := fun p => (∑ i, c i * (if p.1 + i * (p.2 : ZMod m) ∈ S i then (1:ℚ) else 0)); let N :=
    (Fintype.card (ZMod m × ZMod m) : ℚ); (∑ p, (f p - (∑ q, f q)/N)^2)/N ≤ (∑ d ∈ m.divisors,
    (d.totient:ℚ)/(d:ℚ)^2) * ∑ i, c i ^ 2

/-- Proof: `LatinGrid.condition`. -/
def claim_condition : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ), (∀ i, ∃ a b d e : ℕ, a ≤
    b ∧ b ≤ d ∧ d ≤ e ∧ e ≤ m ∧ S i = (Finset.univ.filter (fun x : ZMod m => a ≤ x.val ∧ x.val < b))
    ∪ (Finset.univ.filter (fun x : ZMod m => d ≤ x.val ∧ x.val < e))) → let f : ZMod m × (ZMod m)ˣ →
    ℚ := fun p => (∑ i, c i * (if p.1 + i * (p.2 : ZMod m) ∈ S i then (1:ℚ) else 0)); let N :=
    (Fintype.card (ZMod m × (ZMod m)ˣ) : ℚ); (∑ p, (f p - (∑ q, f q)/N)^2)/N ≤ (m:ℚ)/m.totient * ((∑
    d ∈ m.divisors, (d.totient:ℚ)/(d:ℚ)^2) * ∑ i, c i ^ 2)

/-- Proof: `LatinGrid.unit_variance`. -/
def claim_unit_variance : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ), (∀ i, ∃ a b d e : ℕ, a ≤
    b ∧ b ≤ d ∧ d ≤ e ∧ e ≤ m ∧ S i = (Finset.univ.filter (fun x : ZMod m => a ≤ x.val ∧ x.val < b))
    ∪ (Finset.univ.filter (fun x : ZMod m => d ≤ x.val ∧ x.val < e))) → (∑ d ∈ m.divisors, (1:ℚ)/d)
    ≤ 4 → let f : ZMod m × (ZMod m)ˣ → ℚ := fun p => (∑ i, c i * (if p.1 + i * (p.2 : ZMod m) ∈ S i
    then (1:ℚ) else 0)); let N := (Fintype.card (ZMod m × (ZMod m)ˣ) : ℚ); (∑ p, (f p - (∑ q, f
    q)/N)^2)/N ≤ 32 * ∑ i, c i ^ 2

/-- Proof: `LatinGrid.two_grids`. -/
def claim_two_grids : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ {n : ℕ} [NeZero n] (S : ZMod m → Finset (ZMod m))
          (T : ZMod n → Finset (ZMod n)) (c : ZMod m → ℚ) (b : ZMod n → ℚ), (∀ i, ∃ a b d e : ℕ, a ≤
    b ∧ b ≤ d ∧ d ≤ e ∧ e ≤ m ∧ S i = (Finset.univ.filter (fun x : ZMod m => a ≤ x.val ∧ x.val < b))
    ∪ (Finset.univ.filter (fun x : ZMod m => d ≤ x.val ∧ x.val < e))) → (∀ i, ∃ a b d e : ℕ, a ≤ b ∧
    b ≤ d ∧ d ≤ e ∧ e ≤ n ∧ T i = (Finset.univ.filter (fun x : ZMod n => a ≤ x.val ∧ x.val < b)) ∪
    (Finset.univ.filter (fun x : ZMod n => d ≤ x.val ∧ x.val < e))) → (∑ d ∈ m.divisors, (1:ℚ)/d) ≤
    4 → (∑ d ∈ n.divisors, (1:ℚ)/d) ≤ 4 →
          LatinGrid.variance (fun p : (ZMod m × (ZMod m)ˣ) × (ZMod n × (ZMod n)ˣ) =>
            LatinGrid.unitScore S c p.1 + LatinGrid.unitScore T b p.2) ≤
              32*((∑ j, c j ^ 2) + (∑ l, b l ^ 2))

/-- Proof: `LatinGrid.single`. -/
def claim_single : Prop :=
  LatinGrid.countAt 1 7 5 0 0 = 1

/-- Proof: `LatinGrid.repeated`. -/
def claim_repeated : Prop :=
  LatinGrid.countAt 4 2 2 1 1 = 4 ∧ LatinGrid.countAt 4 2 2 1 3 = 0

/-- Proof: `LatinGrid.composite`. -/
def claim_composite : Prop :=
  LatinGrid.countAt 6 0 2 1 3 = 2 ∧ LatinGrid.countAt 6 0 2 1 4 = 0 ∧
            LatinGrid.countAt 6 2 0 1 3 = 2 ∧ LatinGrid.countAt 6 0 1 1 4 = 1

/-- Proof: `LatinGrid.sign_flip`. -/
def claim_sign_flip : Prop :=
  let U := (Finset.range 4).filter (fun v => v.Coprime 4);
        LatinGrid.atFour (Finset.range 4) 0 = 1/16 ∧ LatinGrid.atFour U 0 = -1/16 ∧
        LatinGrid.atFour (Finset.range 4) 2 = 1/16 ∧ LatinGrid.atFour U 2 = 3/16

/-- Proof: `LatinGrid.good_split`. -/
def claim_good_split : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=k ∧ (∑ d ∈ a.divisors, (1:ℚ)/d) ≤ 4 ∧ (∑ d ∈
    b.divisors, (1:ℚ)/d) ≤ 4

/-- Proof: `LatinGrid.arc_sum`. -/
def claim_arc_sum : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ u v : ZMod m, let d := Nat.gcd v.val m;
          let t : ℚ := (u.val%d : ℕ)
          (∑ j : ZMod m, ((u+j*v).val:ℚ) * ((m:ℚ) - (u+j*v).val)) =
            (m:ℚ) * (((m:ℚ)^2-(d:ℚ)^2)/6+t*(d-t))

/-- Proof: `LatinGrid.folded_identity`. -/
def claim_folded_identity : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ x y : ZMod m,
         let F (z : ZMod m) : ℚ := 2 * ((min z.val (m-z.val) : ℕ) : ℚ)
         let B (z : ZMod m) : ℚ := z.val * ((m:ℚ) - z.val)
         (m:ℚ) * |F x - F y| = 2*B (x+y)+2*B (x-y)-B (x+x)-B (y+y)

/-- Proof: `LatinGrid.mean_cost`. -/
def claim_mean_cost : Prop :=
  ∀ {m : ℕ} [NeZero m], (∑ d ∈ m.divisors, (1:ℚ)/d) ≤ 4 → ∀ j : ZMod m,
         (∑ v : (ZMod m)ˣ, ((Nat.gcd (j-(v:ZMod m)).val m):ℚ)^2) /
           Fintype.card (ZMod m)ˣ ≤ 32*m

/-- Proof: `LatinGrid.tier_inj`. -/
def claim_tier_inj : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ p : (ZMod m × (ZMod m)ˣ), Function.Injective (fun j : ZMod m =>
           let r := (p.1+j*(p.2:ZMod m)).val
           if 2*r < m then 2*r else 2*(m-r)-1)

/-- Proof: `LatinGrid.ideal_condition`. -/
def claim_ideal_condition : Prop :=
  ∀ {m : ℕ} [NeZero m], ∀ {n : ℕ}, (∑ d ∈ m.divisors, (1:ℚ)/d) ≤ 4 → m ≤ n → ∀ p : (ZMod m × (ZMod
    m)ˣ), (∑ q : (ZMod m × (ZMod m)ˣ), |(n:ℚ)/m * (∑ j, |(LatinGrid.tier p j:ℚ) -
          LatinGrid.tier q j|) - m * ((n:ℚ)+1)/3|) / Fintype.card (ZMod m × (ZMod m)ˣ) ≤ 24*n

/-- Proof: `LatinGrid.sorted_val`. -/
def claim_sorted_val : Prop :=
  ∀ {n : ℕ} (r : Fin n → ℕ) (x : Fin n),
         ((LatinGrid.sorted r x).val:ℚ) = ∑ z, if r z < r x + (if z < x then 1 else 0)
         then (1:ℚ) else 0

/-- Proof: `LatinGrid.indep_var`. -/
def claim_indep_var : Prop :=
  ∀ {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι],
         ∀ (s : Finset ι) (f : ι → α → ℚ),
         let μ (i : ι) := (∑ u, f i u)/Fintype.card α
         (∑ p : ι → α, (∑ i ∈ s, (f i (p i)-μ i))^2) / Fintype.card (ι → α) =
         ∑ i ∈ s, (∑ u, (f i u-μ i)^2)/Fintype.card α

/-- Proof: `LatinGrid.stack_position`. -/
def claim_stack_position : Prop :=
  ∀ {a b k n : ℕ} (e : (Fin k ≃ (ZMod a ⊕ ZMod b))) (z : (Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n →
    (ZMod b × (ZMod b)ˣ))) (i : Fin k) (x : Fin n),
         let W (d : ℕ) (v : ZMod d) := if 2*v.val < d then 2*v.val else 2*(d-v.val)-1
         let R (y : Fin n) := Sum.elim
          (fun j => W a ((z.1 y).1 + j*((z.1 y).2:ZMod a)))
          (fun j => W b ((z.2 y).1 + j*((z.2 y).2:ZMod b))) (e i)
         ((LatinGrid.stack e z i x).val:ℚ) =
          ∑ y, if R y < R x + (if y < x then 1 else 0) then (1:ℚ) else 0

/-- Proof: `LatinGrid.group_cost`. -/
def claim_group_cost : Prop :=
  ∀ {m n : ℕ} [NeZero m] {x y : Fin n}, x ≠ y → (∑ d ∈ m.divisors, (1:ℚ)/d) ≤ 4 → m ≤ n → (∑ g : Fin
    n → (ZMod m × (ZMod m)ˣ), |(∑ j : ZMod m,
          |((LatinGrid.placed g j x).val:ℚ) - (LatinGrid.placed g j y).val|) -
          m*((n:ℚ)+1)/3|) / Fintype.card (Fin n → (ZMod m × (ZMod m)ˣ)) ≤ 32*n+10*m

/-- Proof: `LatinGrid.expected_raw`. -/
def claim_expected_raw : Prop :=
  ∀ k n : ℕ, 2 ≤ k → k ≤ n → ∃ a b : ℕ, ∃ _ : NeZero a, ∃ _ : NeZero b, a+b=k ∧ (∑ d ∈ a.divisors,
    (1:ℚ)/d) ≤ 4 ∧ (∑ d ∈ b.divisors, (1:ℚ)/d) ≤ 4 ∧ ∃ e : (Fin k ≃ (ZMod a ⊕ ZMod b)), (∑ z : (Fin
    n → (ZMod a × (ZMod a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ)), let P := LatinGrid.stack e z; (∑ x,
    ∑ y, if x < y then
              |(∑ i : Fin k, |((P i x).val:ℚ) - (P i y).val|) - k*((n:ℚ)+1)/3| else 0)) /
    Fintype.card ((Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ))) ≤ 38*(n:ℚ)^3

/-- Proof: `LatinGrid.some_raw`. -/
def claim_some_raw : Prop :=
  ∀ k n : ℕ, 2 ≤ k → k ≤ n → ∃ P : Fin k → Equiv.Perm (Fin n), (∑ x, ∑ y, if x < y then
              |(∑ i : Fin k, |((P i x).val:ℚ) - (P i y).val|) - k*((n:ℚ)+1)/3| else 0) ≤ 38*(n:ℚ)^3

/-- Proof: `LatinGrid.raw_repeats`. -/
def claim_raw_repeats : Prop :=
  ∀ (e : Fin 2 ≃ (ZMod 1 ⊕ ZMod 1))
          (z : (Fin 10 → (ZMod 1 × (ZMod 1)ˣ)) × (Fin 10 → (ZMod 1 × (ZMod 1)ˣ)))
          (x : Fin 10), LatinGrid.stack e z 0 x = LatinGrid.stack e z 1 x

/-- Proof: `LatinGrid.six_path`. -/
def claim_six_path : Prop :=
  List.map (fun j : ZMod 6 => LatinGrid.will (j*1)) [0,1,2,3,4,5] =
            [0,2,4,5,3,1] ∧
          List.map (fun j : ZMod 6 => LatinGrid.will (j*2)) [0,1,2,3,4,5] =
            [0,4,3,0,4,3]

/-- Proof: `LatinGrid.tie_count`. -/
def claim_tie_count : Prop :=
  (LatinGrid.sorted (fun _ : Fin 2 => 0) 0).val = 0 ∧
          (LatinGrid.sorted (fun _ : Fin 2 => 0) 1).val = 1 ∧
          (Finset.univ.filter (fun _ : Fin 2 => (0:ℕ) < 0)).card = 0

/-- Proof: `LatinGrid.spare`. -/
def claim_spare : Prop :=
  ∀ {k n : ℕ} (P : Fin k → Equiv.Perm (Fin n)), 4*k+2 ≤ n →
          ∀ (i : Fin k) (x : Fin n), ∃ y : Fin n, |((P i y).val:ℚ) - (P i x).val| ≤ 2*k ∧
           (∀ j, P i y ≠ P j x) ∧ (∀ j, P i x ≠ P j y)

/-- Proof: `LatinGrid.repair`. -/
def claim_repair : Prop :=
  ∀ {k n : ℕ}, 4*k+2 ≤ n → ∀ (B : Finset (Fin k × Fin n))
          (P : Fin k → Equiv.Perm (Fin n)),
          (∀ i j x, i ≠ j → P i x = P j x → (i,x) ∈ B ∨ (j,x) ∈ B) →
           ∃ L : LatinRectangle.Rectangle k n, (∑ x, ∑ y, if x < y then
              |(∑ i : Fin k, |((L.pos i x).val:ℚ) - (L.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) ≤ (∑
    x, ∑ y, if x < y then
              |(∑ i : Fin k, |((P i x).val:ℚ) - (P i y).val|) - k*((n:ℚ)+1)/3| else 0) +
    4*k*n*(B.card:ℚ)

/-- Proof: `LatinGrid.step_twice`. -/
def claim_step_twice : Prop :=
  ∀ {k n : ℕ} (a : Fin k × Bool), ∀ p : Fin n,
         LatinGrid.step a (LatinGrid.step a p) = p

/-- Proof: `LatinGrid.step_inj`. -/
def claim_step_inj : Prop :=
  ∀ {k n : ℕ} {p : Fin n}, (k ≤ p.val ∧ p.val+k < n) →
          Function.Injective (fun a : Fin k × Bool => LatinGrid.step a p)

/-- Proof: `LatinGrid.gap_far`. -/
def claim_gap_far : Prop :=
  ∀ {k n : ℕ} {p q : Fin n},
         (k ≤ p.val ∧ p.val+k < n) → (k ≤ q.val ∧ q.val+k < n) →
         p.val+2*k ≤ q.val →
         (∑ a : Fin k × Bool,
           (|((LatinGrid.step a p).val:ℚ) - (LatinGrid.step a q).val| -
             |(p.val:ℚ) - q.val|))/Fintype.card (Fin k × Bool) = 0

/-- Proof: `LatinGrid.shake_raw`. -/
def claim_shake_raw : Prop :=
  ∀ {k n : ℕ} [NeZero k] (P : (Fin k → Equiv.Perm (Fin n))), k^3 ≤ n^2 → (∑ ω : (Fin k → Fin k ×
    Bool), let Q := LatinGrid.shaken P ω; (∑ x, ∑ y, if x < y then
              |(∑ i : Fin k, |((Q i x).val:ℚ) - (Q i y).val|) - k*((n:ℚ)+1)/3| else 0)) /
    (Fintype.card (Fin k → Fin k × Bool) : ℚ) ≤ (∑ x, ∑ y, if x < y then
              |(∑ i : Fin k, |((P i x).val:ℚ) - (P i y).val|) - k*((n:ℚ)+1)/3| else 0) + 10*(n:ℚ)^3

/-- Proof: `LatinGrid.marks_cover`. -/
def claim_marks_cover : Prop :=
  ∀ {k n : ℕ} (P : (Fin k → Equiv.Perm (Fin n))) (T : Fin k → Fin n → ℚ) (ω : (Fin k → Fin k ×
    Bool)),
         ∀ i j x, i ≠ j → LatinGrid.step (ω i) (P i x) = LatinGrid.step (ω j) (P j x) →
          (i,x) ∈ LatinGrid.marks P T ω ∨ (j,x) ∈ LatinGrid.marks P T ω

/-- Proof: `LatinGrid.one_site`. -/
def claim_one_site : Prop :=
  ∀ {k n : ℕ} {p : Fin n}, (k ≤ p.val ∧ p.val+k < n) →
          ∀ q : Fin n, (∑ a : Fin k × Bool, if q = LatinGrid.step a p then (1:ℚ) else 0) /
          Fintype.card (Fin k × Bool) ≤ 1/(2*k)

/-- Proof: `LatinGrid.collision`. -/
def claim_collision : Prop :=
  ∀ {k n : ℕ} [NeZero k] (P : (Fin k → Equiv.Perm (Fin n))) {i j : Fin k} {x : Fin n},
          j ≠ i → (k ≤ (P i x).val ∧ (P i x).val+k < n) → (∑ ω : (Fin k → Fin k × Bool),
            if LatinGrid.step (ω j) (P j x) = LatinGrid.step (ω i) (P i x)
            then (1:ℚ) else 0) / (Fintype.card (Fin k → Fin k × Bool) : ℚ) ≤ 1/(2*k)

/-- Proof: `LatinGrid.rank_expected`. -/
def claim_rank_expected : Prop :=
  ∀ {k m n : ℕ} [NeZero m] (x : Fin n) (j : ZMod m), 0 < k →
          (∑ g : (Fin n → ZMod m × (ZMod m)ˣ), |((LatinGrid.placed g j x).val:ℚ) -
    n/(m:ℚ)*LatinGrid.tier (g x) j|) /
          Fintype.card (Fin n → ZMod m × (ZMod m)ˣ) ≤ 1+n/(m:ℚ)+(n+(k:ℚ)^2)/(2*k)

/-- Proof: `LatinGrid.grid_spaced`. -/
def claim_grid_spaced : Prop :=
  ∀ {a b k n : ℕ} [NeZero a] [NeZero b], a+b=k → 0 < n → ∀ (e : (Fin k ≃ (ZMod a ⊕ ZMod b))) (z :
    (Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ))) (x : Fin n) (r R : ℚ), 0 ≤ R →
          ((Finset.univ.filter (fun i : Fin k => |LatinGrid.grid e z i x - r| ≤ R)).card:ℚ)
           ≤ 2+2*R*k/n

/-- Proof: `LatinGrid.mean_grid_mass`. -/
def claim_mean_grid_mass : Prop :=
  ∀ {k n a b : ℕ} [NeZero a] [NeZero b], 0 < k → 2*k ≤ n → a+b=k → ∀ e : (Fin k ≃ (ZMod a ⊕ ZMod
    b)), (∑ z : (Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ)), (∑ i, ∑ x,
    |((LatinGrid.stack e z i x).val:ℚ) - LatinGrid.grid e z i x|)) / Fintype.card ((Fin n → (ZMod a
    × (ZMod a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ))) ≤ (n:ℚ)*(3*(n:ℚ)+(k:ℚ)^2)

/-- Proof: `LatinGrid.grid_marks`. -/
def claim_grid_marks : Prop :=
  ∀ {k n a b : ℕ} [NeZero a] [NeZero b] [NeZero k], 2*k ≤ n → a+b=k → ∀ e : (Fin k ≃ (ZMod a ⊕ ZMod
    b)), (∑ z : (Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ)), (∑ ω : (Fin k → Fin
    k × Bool), ((LatinGrid.marks (LatinGrid.stack e z) (LatinGrid.grid e z)
    ω).card:ℚ))/(Fintype.card (Fin k → Fin k × Bool) : ℚ)) / Fintype.card ((Fin n → (ZMod a × (ZMod
    a)ˣ)) × (Fin n → (ZMod b × (ZMod b)ˣ))) ≤ 6*(k:ℚ)^2+7*n

/-- Proof: `LatinGrid.expected_price`. -/
def claim_expected_price : Prop :=
  ∀ {a b k n : ℕ} [NeZero a] [NeZero b] [NeZero k],
           a+b=k → 4*k+2 ≤ n → k^3 ≤ n^2 → (∑ d ∈ a.divisors, (1:ℚ)/d) ≤ 4 → (∑ d ∈ b.divisors,
    (1:ℚ)/d) ≤ 4 → ∀ e : (Fin k ≃ (ZMod a ⊕ ZMod b)), (∑ z : (Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n
    → (ZMod b × (ZMod b)ˣ)), (∑ ω : (Fin k → Fin k × Bool),
  let P := LatinGrid.shaken (LatinGrid.stack e z) ω; (∑ x, ∑ y, if x < y then
              |(∑ i : Fin k, |((P i x).val:ℚ) - (P i y).val|) - k*((n:ℚ)+1)/3| else 0) +
    4*k*n*((LatinGrid.marks (LatinGrid.stack e z) (LatinGrid.grid e z) ω).card:ℚ))/(Fintype.card
    (Fin k → Fin k × Bool) : ℚ)) / Fintype.card ((Fin n → (ZMod a × (ZMod a)ˣ)) × (Fin n → (ZMod b ×
    (ZMod b)ˣ))) ≤ 79*(n:ℚ)^3

/-- Proof: `LatinGrid.centers`. -/
def claim_centers : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 4*k+2 ≤ n → k^3 ≤ n^2 → ∃ L : LatinRectangle.Rectangle k n, (∑ x, ∑ y, if x < y
    then
              |(∑ i : Fin k, |((L.pos i x).val:ℚ) - (L.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) ≤
    79*(n:ℚ)^3

/-- Proof: `LatinGrid.latin_entries`. -/
def claim_latin_entries : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 4*k+2 ≤ n → k^3 ≤ n^2 → ∃ L : (Fin k → Equiv.Perm (Fin n)), (∀ j,
    Function.Injective (fun i => L i j)) ∧ (∑ x, ∑ y, if x < y then
              |(∑ i : Fin k, |(((L i).symm x).val:ℚ) - ((L i).symm y).val|) - k*((n:ℚ)+1)/3| else 0)
    ≤ 79*(n:ℚ)^3

/-- Proof: `LatinGrid.new_clash`. -/
def claim_new_clash : Prop :=
  LatinGrid.opening false 0 0 = LatinGrid.opening false 1 0 ∧
          (∀ j, LatinGrid.traded false 1 0 j ≠ LatinGrid.traded false 1 1 j) ∧
          LatinGrid.traded false 1 1 0 = LatinGrid.traded false 1 2 0

/-- Proof: `LatinGrid.all_rows_clear`. -/
def claim_all_rows_clear : Prop :=
  (∀ j i l, LatinGrid.traded false 0 i j = LatinGrid.traded false 0 l j → i = l) ∧
          (∀ j i l, LatinGrid.traded true 1 i j = LatinGrid.traded true 1 l j → i = l)

/-- Proof: `LatinGrid.edge_clash`. -/
def claim_edge_clash : Prop :=
  LatinGrid.coincident 0 = 12 ∧ LatinGrid.coincident 3 = 6 ∧
          (∑ a : Fin 3 × Bool, (LatinGrid.step a (3 : Fin 14)).val) = 18 ∧
          (∑ a : Fin 3 × Bool, (LatinGrid.step a (0 : Fin 14)).val) = 6

/-- Proof: `LatinGrid.three_cast`. -/
def claim_three_cast : Prop :=
  ∀ {k n : ℕ} (P : (Fin k → Equiv.Perm (Fin n))), let D (x y : ℕ) := (x-y)+(y-x)
          ((∑ x, ∑ y, if x < y then
           D (3 * ∑ i, D (P i x).val (P i y).val) (k*(n+1)) else 0 : ℕ) : ℚ) = 3 * (∑ x, ∑ y, if x <
    y then
              |(∑ i : Fin k, |((P i x).val:ℚ) - (P i y).val|) - k*((n:ℚ)+1)/3| else 0)

/-- Proof: `LatinGrid.display_score`. -/
def claim_display_score : Prop :=
  3 * LatinRectangle.imbalance LatinGrid.exampleTable = 504 ∧
          3 * LatinGrid.raw LatinGrid.displayed = 480

/-- Proof: `LatinGrid.locate_read`. -/
def claim_locate_read : Prop :=
  (∀ i j, LatinGrid.locate i (LatinGrid.textRow i j) = j) ∧
          (∀ i x, LatinGrid.textRow i (LatinGrid.locate i x) = x) ∧
          (∀ j i l, LatinGrid.textRow i j = LatinGrid.textRow l j → i = l) ∧
          (∀ x i l, LatinGrid.locate i x = LatinGrid.locate l x → i = l)

/-- Proof: `LatinGrid.original_rows`. -/
def claim_original_rows : Prop :=
  ∀ a i p q, LatinGrid.opening a i p = LatinGrid.opening a i q → p = q

/-- Proof: `LatinGrid.broad_centers`. -/
def claim_broad_centers : Prop :=
  ∀ k n q : ℕ, 2 ≤ k → 2 ≤ q → q*k ≤ (q-1)*(n-1) → ∃ L : LatinRectangle.Rectangle k n, (∑ x, ∑ y, if
    x < y then |(∑ i : Fin k, |((L.pos i x).val:ℚ) - ((L.pos i y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0)
    ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3

/-- Proof: `LatinGrid.broad_entries`. -/
def claim_broad_entries : Prop :=
  ∀ k n q : ℕ, 2 ≤ k → 2 ≤ q → q*k ≤ (q-1)*(n-1) → ∃ A : (Fin k → Equiv.Perm (Fin n)), (∀ j,
    Function.Injective (fun i => A i j)) ∧ (∑ x, ∑ y, if x < y then |(∑ i : Fin k, |(((A i).symm
    x).val:ℚ) - (((A i).symm y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3

/-- Proof: `LatinGrid.half_height`. -/
def claim_half_height : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ L : LatinRectangle.Rectangle k (2*k+1), (∑ x, ∑ y, if x < y then |(∑ i : Fin k,
    |((L.pos i x).val:ℚ) - ((L.pos i y).val:ℚ)|) - k*(((2*k+1:ℕ):ℚ)+1)/3| else 0) ≤
    2^50*((2*k+1:ℕ):ℚ)^3

/-- Proof: `LatinGrid.scale_choice`. -/
def claim_scale_choice : Prop :=
  ∀ {n : ℕ}, 0 < n → ∃ s : ℕ, 0 < s ∧ n ≤ s^2 ∧ s^2 ≤ 4*n

/-- Proof: `LatinGrid.basic_bound`. -/
def claim_basic_bound : Prop :=
  ∀ {k n : ℕ}, k < n → ∃ L : LatinRectangle.Rectangle k n, (∑ x, ∑ y, if x < y then |(∑ i : Fin k,
    |((L.pos i x).val:ℚ) - ((L.pos i y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) ≤ (n:ℚ)^4

/-- Proof: `LatinGrid.sparse_rows`. -/
def claim_sparse_rows : Prop :=
  ∀ {k n s : ℕ}, 0 < s → n ≤ s^2 → 2 ≤ k → k < n → ∃ P : (Fin k → Equiv.Perm (Fin n)), (∀ (x : Fin
    n) (l r : ℕ), l ≤ r → r ≤ n →
          (∑ i, if l ≤ (P i x).val ∧ (P i x).val < r then (1:ℚ) else 0) ≤
           k/((n:ℚ)-1)*((r:ℚ)-l) + 1300*s) ∧ (∑ x, ∑ y, if x < y then |(∑ i : Fin k, |((P i
    x).val:ℚ) - ((P i y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) ≤ 76*(n:ℚ)^3

/-- Proof: `LatinGrid.large_layout`. -/
def claim_large_layout : Prop :=
  ∀ {k n q s : ℕ}, 0 < s → n ≤ s^2 → 2 ≤ q → 2 ≤ k →
          q*k ≤ (q-1)*(n-1) → 4*(262144*q^2*s : ℕ) ≤ n → ∃ L : LatinRectangle.Rectangle k n, (∑ x, ∑
    y, if x < y then |(∑ i : Fin k, |((L.pos i x).val:ℚ) - ((L.pos i y).val:ℚ)|) - k*((n:ℚ)+1)/3|
    else 0) ≤ 76*(n:ℚ)^3 + 166*(n:ℚ)^2*((262144*q^2*s : ℕ):ℚ)^2

/-- Proof: `LatinGrid.margin`. -/
def claim_margin : Prop :=
  ∀ {n k s q ℓ : ℕ}, 2 ≤ q → 2 ≤ k → q*k ≤ (q-1)*(n-1) → (262144*q^2*s : ℕ) ≤ ℓ → (k/((n:ℚ)-1))*ℓ +
    3900*s + 131072*q*(s:ℚ) ≤ ℓ

/-- Proof: `LatinGrid.loc_mean`. -/
def claim_loc_mean : Prop :=
  ∀ {n m : ℕ} [NeZero m] (x : Fin n) (p : (ZMod m × (ZMod m)ˣ)) (j : ZMod m), (∑ g : (Fin n → (ZMod
    m × (ZMod m)ˣ)), ((LatinGrid.placed (Function.update g x p) j x).val:ℚ)) / Fintype.card (Fin n →
    (ZMod m × (ZMod m)ˣ)) = (((n:ℚ)-1)*LatinGrid.tier p j +
              ∑ z ∈ Finset.univ.erase x, ((if z < x then 1 else 0 : ℕ):ℚ)) / m

/-- Proof: `LatinGrid.symm_power_moment`. -/
def claim_symm_power_moment : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] {s : ℕ},
          0 < s → ∀ f : α → ℕ, (∀ u, f u ≤ s) →
          (∑ x, (∑ y, (1+1/(s:ℚ))^(f x) / (1+1/(s:ℚ))^(f y)) / Fintype.card α) /
            Fintype.card α ≤
          1 + 9*((∑ x, ((f x:ℚ)-(∑ y, (f y:ℚ))/Fintype.card α)^2)/Fintype.card α)/(s:ℚ)^2

/-- Proof: `LatinGrid.overload`. -/
def claim_overload : Prop :=
  ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
          {q s ℓ : ℕ}, 2 ≤ q → 0 < s → ℓ ≤ 2*(262144*q^2*s : ℕ) → ∀ f : ι → α → ℕ,
          (∀ i u, f i u ≤ 1) →
          (∑ i, (∑ u, (f i u:ℚ))/Fintype.card α) + 131072*q*(s:ℚ) ≤ ℓ →
          LatinGrid.odds (fun g : ι → α => ℓ < ∑ i, f i (g i)) ≤ 1/(2:ℚ)^(12*s)

/-- Proof: `LatinGrid.colorBin`. -/
def claim_colorbin : Prop :=
  ∀ {k n w : ℕ}, k < n → ∀ S : Fin k → Finset (Fin n),
          (∀ i, (S i).card = w) → (∀ x, (Finset.univ.filter (fun i => x ∈ S i)).card ≤ w) →
          ∃ e : (i : Fin k) → (Fin w ≃ ↥(S i)), ∀ j, Function.Injective (fun i => (e i j).val)

/-- Proof: `LatinGrid.realize_bins`. -/
def claim_realize_bins : Prop :=
  ∀ {k n b : ℕ}, k < n → ∀ (bin : Fin n → Fin b) (D : Fin k → Fin n → Fin b),
          (∀ i d, (Finset.univ.filter (fun x => D i x = d)).card = (Finset.univ.filter (fun p => bin
    p = d)).card) →
          (∀ d x, (Finset.univ.filter (fun i => D i x = d)).card ≤ (Finset.univ.filter (fun p => bin
    p = d)).card) →
          ∃ R : LatinRectangle.Rectangle k n, ∀ i x, bin (R.pos i x) = D i x

/-- Proof: `LatinGrid.Strip.shift_mean`. -/
def claim_strip_shift_mean : Prop :=
  ∀ {n w : ℕ} (g : LatinGrid.Strip n w) (p : Fin n),
          (3*w ≤ p.val ∧ p.val+3*w < n) →
          (∑ u : Fin (2*w), (g.center (g.land u p) - p.val))/Fintype.card (Fin (2*w)) = 0

/-- Proof: `LatinGrid.Strip.capacity_risk`. -/
def claim_strip_capacity_risk : Prop :=
  ∀ {q k n s : ℕ} (b : LatinGrid.Strip n (262144*q^2*s : ℕ)) (P : (Fin k → Equiv.Perm (Fin n))), (∀
    (x : Fin n) (l r : ℕ), l ≤ r → r ≤ n →
          (∑ i, if l ≤ (P i x).val ∧ (P i x).val < r then (1:ℚ) else 0) ≤
           k/((n:ℚ)-1)*((r:ℚ)-l) + 1300*s) → 0 < s → n ≤ s^2 → 2 ≤ q → 2 ≤ k → q*k ≤ (q-1)*(n-1) →
          LatinGrid.odds (fun ω : Fin k → Fin (2*(262144*q^2*s : ℕ)) => ∃ (x : Fin n) (d : Fin
    (b.last+1)),
            b.len d < (Finset.univ.filter (fun i => b.land (ω i) (P i x) = d)).card) ≤ 1/4

/-- Proof: `LatinGrid.palette_variance`. -/
def claim_palette_variance : Prop :=
  ∀ {n b k : ℕ} (bin : Fin n → Fin b) (C : Fin n → ℚ),
          (∀ x y, bin x = bin y → C x = C y) →
          (∀ d, ∑ x ∈ Finset.univ.filter (fun x => bin x = d), ((x.val:ℚ)-C x) = 0) →
          ∀ {w : ℚ}, 0 ≤ w → (∀ x : Fin n, |(x.val:ℚ)-C x| ≤ w) →
          ∀ p : Fin k → Fin n, Function.Injective p → ∀ c : Fin k → ℚ, (∀ i, |c i| ≤ 1) →
          let U := {r : Equiv.Perm (Fin n) // ∀ x, bin (r x) = bin x}
          (∑ r : U, (∑ i, c i * (((r.val (p i)).val:ℚ) - C (p i)))^2) / Fintype.card U ≤
            2*(k:ℚ)*w^2

/-- Proof: `LatinGrid.Strip.joint`. -/
def claim_strip_joint : Prop :=
  ∀ {k n q s : ℕ} (_g : LatinGrid.Strip n (262144*q^2*s : ℕ)) (P : (Fin k → Equiv.Perm (Fin n))), (∀
    (x : Fin n) (l r : ℕ), l ≤ r → r ≤ n →
          (∑ i, if l ≤ (P i x).val ∧ (P i x).val < r then (1:ℚ) else 0) ≤
           k/((n:ℚ)-1)*((r:ℚ)-l) + 1300*s) → 0 < s → n ≤ s^2 → 2 ≤ q → 2 ≤ k → q*k ≤ (q-1)*(n-1) → ∃
    L : LatinRectangle.Rectangle k n, (∑ x, ∑ y, if x < y then |(∑ i : Fin k, |((L.pos i x).val:ℚ) -
    ((L.pos i y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) ≤ (∑ x, ∑ y, if x < y then |(∑ i : Fin k, |((P i
    x).val:ℚ) - ((P i y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) + 160*(k:ℚ)*n*((262144*q^2*s : ℕ):ℚ)^2 +
    6*(n:ℚ)^2*s*(262144*q^2*s : ℕ)

/-- Proof: `LatinGrid.seven_read`. -/
def claim_seven_read : Prop :=
  (∀ i j, LatinGrid.locateSeven i (LatinGrid.entrySeven i j) = j) ∧
          (∀ i x, LatinGrid.entrySeven i (LatinGrid.locateSeven i x) = x) ∧
          (∀ j i l, LatinGrid.entrySeven i j = LatinGrid.entrySeven l j → i = l) ∧
          (∀ x i l, LatinGrid.locateSeven i x = LatinGrid.locateSeven l x → i = l)

/-- Proof: `LatinGrid.seven_score`. -/
def claim_seven_score : Prop :=
  LatinRectangle.imbalance LatinGrid.seven = 52 ∧ LatinGrid.raw LatinGrid.sevenRows = 44

/-- Proof: `LatinGrid.equality_control`. -/
def claim_equality_control : Prop :=
  (2:ℕ)*3 = (2-1)*(7-1) ∧ ¬ (2:ℕ)*3 ≤ (2-1)*(6-1) ∧
          (3:ℕ)*4 = (3-1)*(7-1) ∧ ¬(2:ℕ)*4 ≤ (2-1)*(7-1)

/-- Proof: `LatinGrid.large_control`. -/
def claim_large_control : Prop :=
  let k : ℕ := 2^51
          let n : ℕ := 2*k+1
          let s : ℕ := 2^26+1
          2*k = (2-1)*(n-1) ∧ n < 4*k+2 ∧ n^2 < k^3 ∧
          4*(262144*2^2*s) ≤ n ∧ n ≤ s^2 ∧ s^2 ≤ 4*n ∧ 2^46*2^4 < k

/-- Proof: `LatinGrid.shared_ok`. -/
def claim_shared_ok : Prop :=
  ∀ u : Fin 4, ¬ ∃ (x : Fin 9) (d : LatinGrid.mini.Idx), LatinGrid.mini.len d <
          (Finset.univ.filter (fun i => LatinGrid.mini.land u (LatinGrid.posNine i x) = d)).card

/-- Proof: `LatinGrid.split_bad`. -/
def claim_split_bad : Prop :=
  LatinGrid.mini.overflow LatinGrid.nineRows ![0,1,1,0] ∧
          (Finset.univ.filter (fun i => LatinGrid.mini.land (![0,1,1,0] i) (LatinGrid.posNine i 0) =
    1)).card = 4 ∧
          LatinGrid.mini.len 1 = 2

/-- Proof: `LatinGrid.missing_factor`. -/
def claim_missing_factor : Prop :=
  (3:ℕ) ≤ (4-1)*(2-1) ∧ ¬(4:ℕ)*3 ≤ (4-1)*(2-1) ∧
         ¬ Nonempty (LatinRectangle.Rectangle 3 2)

/-- Proof: `LatinGrid.flap_read`. -/
def claim_flap_read : Prop :=
  List.map (fun u => (LatinGrid.oddTail.land u 4).val) [0,1,2,3,4,5,6,7] =
          [0,0,0,1,1,1,1,1] ∧ List.map (fun u => (LatinGrid.oddTail.land u 7).val)
          [0,1,2,3,4,5,6,7] = [2,2,2,1,1,1,1,1] ∧
          (∀ u, (LatinGrid.oddTail.land u 11).val = 2 ∧ (LatinGrid.oddTail.land u 12).val = 3) ∧
          LatinGrid.oddTail.len 3 = 7

/-- Proof: `LatinFloor.uniform_cubic`. -/
def claim_uniform_cubic : Prop :=
  ∀ a : ℝ, 0 < a → a < (6 / Real.pi^2) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k :
    ℕ, 2 ≤ k → (k:ℝ) ≤ a*n → (∀ R : LatinRectangle.Rectangle k n, c*(n:ℝ)^3 ≤ (((∑ x : Fin n, ∑ y :
    Fin n, if x < y then |(∑ i : Fin k, |((R.pos i x).val:ℚ) - (R.pos i y).val|) - k*((n:ℚ)+1)/3|
    else 0) : ℚ) : ℝ)) ∧ ∃ B : LatinRectangle.Rectangle k n, (((∑ x : Fin n, ∑ y : Fin n, if x < y
    then |(∑ i : Fin k, |((B.pos i x).val:ℚ) - (B.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) : ℚ) : ℝ)
    ≤ C*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle k n, (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i
    : Fin k, |((B.pos i x).val:ℚ) - (B.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) ≤ (∑ x : Fin n, ∑ y :
    Fin n, if x < y then |(∑ i : Fin k, |((R.pos i x).val:ℚ) - (R.pos i y).val|) - k*((n:ℚ)+1)/3|
    else 0)

/-- Proof: `LatinFloor.rounded_cubic`. -/
def claim_rounded_cubic : Prop :=
  ∀ a : ℝ, 0 < a → a < (6 / Real.pi^2) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k :
    ℕ, (k = ⌊a*n⌋₊ ∨ k = ⌈a*n⌉₊) → 2 ≤ k ∧ (∀ R : LatinRectangle.Rectangle k n, c*(n:ℝ)^3 ≤ (((∑ x :
    Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |((R.pos i x).val:ℚ) - (R.pos i y).val|) -
    k*((n:ℚ)+1)/3| else 0) : ℚ) : ℝ)) ∧ ∃ B : LatinRectangle.Rectangle k n, (((∑ x : Fin n, ∑ y :
    Fin n, if x < y then |(∑ i : Fin k, |((B.pos i x).val:ℚ) - (B.pos i y).val|) - k*((n:ℚ)+1)/3|
    else 0) : ℚ) : ℝ) ≤ C*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle k n, (∑ x : Fin n, ∑ y : Fin n,
    if x < y then |(∑ i : Fin k, |((B.pos i x).val:ℚ) - (B.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) ≤
    (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |((R.pos i x).val:ℚ) - (R.pos i y).val|)
    - k*((n:ℚ)+1)/3| else 0)

/-- Proof: `LatinFloor.cubic_on_entries`. -/
def claim_cubic_on_entries : Prop :=
  ∀ a : ℝ, 0 < a → a < (6 / Real.pi^2) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k :
    ℕ, 2 ≤ k → (k:ℝ) ≤ a*n → (∀ V : (Fin k → Equiv.Perm (Fin n)), (∀ j, Function.Injective (fun i =>
    V i j)) → c*(n:ℝ)^3 ≤ (((∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((V i).symm
    x).val:ℚ) - ((V i).symm y).val|) - k*((n:ℚ)+1)/3| else 0) : ℚ) : ℝ)) ∧ ∃ B : (Fin k → Equiv.Perm
    (Fin n)), (∀ j, Function.Injective (fun i => B i j)) ∧ (((∑ x : Fin n, ∑ y : Fin n, if x < y
    then |(∑ i : Fin k, |(((B i).symm x).val:ℚ) - ((B i).symm y).val|) - k*((n:ℚ)+1)/3| else 0) : ℚ)
    : ℝ) ≤ C*(n:ℝ)^3 ∧ ∀ V : (Fin k → Equiv.Perm (Fin n)), (∀ j, Function.Injective (fun i => V i
    j)) → (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val:ℚ) - ((B
    i).symm y).val|) - k*((n:ℚ)+1)/3| else 0) ≤ (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin
    k, |(((V i).symm x).val:ℚ) - ((V i).symm y).val|) - k*((n:ℚ)+1)/3| else 0)

/-- Proof: `LatinFloor.column_iff`. -/
def claim_column_iff : Prop :=
  ∀ {k n : ℕ} (V : (Fin k → Equiv.Perm (Fin n))), (∀ j, Function.Injective (fun i => V i j)) ↔ (∀ x,
    Function.Injective (fun i => (V i).symm x))

/-- Proof: `LatinFloor.cubic_constants`. -/
def claim_cubic_constants : Prop :=
  ∀ {n k : ℕ} {a : ℝ}, 0 < a → a < (6 / Real.pi^2) → max 9 ⌈3/a⌉₊ ≤ n → 2 ≤ k → (k:ℝ) ≤ a*n → (∀ R :
    LatinRectangle.Rectangle k n, ((6 / Real.pi^2)-a)/12*(n:ℝ)^3 ≤ ((LatinRectangle.imbalance R : ℚ)
    : ℝ)) ∧ ∃ B : LatinRectangle.Rectangle k n, ((LatinRectangle.imbalance B : ℚ) : ℝ) ≤
    2^54*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance B ≤
    LatinRectangle.imbalance R

/-- Proof: `LatinFloor.ceiling_window`. -/
def claim_ceiling_window : Prop :=
  ∀ {a : ℝ} {n k : ℕ}, 0 < a → a < (6 / Real.pi^2) → max (max 9 ⌈3/a⌉₊) ⌈2/((6 / Real.pi^2)-a)⌉₊ ≤ n
    → 2 ≤ k → k ≤ ⌈a*n⌉₊ → (∀ R : LatinRectangle.Rectangle k n, ((6 / Real.pi^2)-a)/24*(n:ℝ)^3 ≤
    ((LatinRectangle.imbalance R : ℚ) : ℝ)) ∧ ∃ B : LatinRectangle.Rectangle k n,
    ((LatinRectangle.imbalance B : ℚ) : ℝ) ≤ 2^54*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle k n,
    LatinRectangle.imbalance B ≤ LatinRectangle.imbalance R

/-- Proof: `LatinFloor.floor_boundary`. -/
def claim_floor_boundary : Prop :=
  ∀ n : ℕ, 24 ≤ n → 2 ≤ ⌊(6 / Real.pi^2)*n⌋₊ ∧ (∀ R : LatinRectangle.Rectangle ⌊(6 / Real.pi^2)*n⌋₊
    n, (n:ℝ)^2/96 ≤ (LatinRectangle.imbalance R:ℝ)) ∧ ∃ B : LatinRectangle.Rectangle ⌊(6 /
    Real.pi^2)*n⌋₊ n, (LatinRectangle.imbalance B:ℝ) ≤ 2^54*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle
    ⌊(6 / Real.pi^2)*n⌋₊ n, LatinRectangle.imbalance B ≤ LatinRectangle.imbalance R

/-- Proof: `LatinFloor.endpoint_bound`. -/
def claim_endpoint_bound : Prop :=
  ∀ {k n : ℕ}, 0 < k → 24 ≤ n → (k:ℝ) ≤ (6 / Real.pi^2)*n → ∀ R : LatinRectangle.Rectangle k n,
    (n:ℝ)^2/96 ≤ (((∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |((R.pos i x).val:ℚ) -
    (R.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) : ℚ) : ℝ)

/-- Proof: `LatinFloor.room_four`. -/
def claim_room_four : Prop :=
  ∀ {n k : ℕ}, 9 ≤ n → (k:ℝ) ≤ (6 / Real.pi^2)*n → 4*k ≤ (4-1)*(n-1)

/-- Proof: `LatinFloor.finite_lower`. -/
def claim_finite_lower : Prop :=
  ∀ {k n : ℕ}, 0 < k → 2 ≤ n → ∀ R : LatinRectangle.Rectangle k n, (n:ℝ)^3/12 * ((6 / Real.pi^2) -
    (k:ℝ)/n) + (n:ℝ)*((k:ℝ)-3)/24 ≤ (((∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k,
    |((R.pos i x).val:ℚ) - (R.pos i y).val|) - k*((n:ℚ)+1)/3| else 0) : ℚ) : ℝ)

/-- Proof: `LatinFloor.energy_eq_cut_sum`. -/
def claim_energy_eq_cut_sum : Prop :=
  ∀ {n : ℕ} (v : Fin n → ℝ) (P : Equiv.Perm (Fin n)), (∑ x, v x) = 0 → (-(∑ x, ∑ y, v x * v y * |((P
    x).val:ℝ) - (P y).val|)) = 2 * ∑ j ∈ Finset.range n, (∑ x, if (P x).val < j then v x else 0)^2

/-- Proof: `LatinFloor.prefix_half`. -/
def claim_prefix_half : Prop :=
  ∀ {n : ℕ} (v : Fin n → ℝ) (P : Equiv.Perm (Fin n)), (∑ x, v x) = 0 → (∑ x, (v x)^2)/2 ≤ (-(∑ x, ∑
    y, v x * v y * |((P x).val:ℝ) - (P y).val|))

/-- Proof: `LatinFloor.signed_real`. -/
def claim_signed_real : Prop :=
  ∀ {k n : ℕ} (R : LatinRectangle.Rectangle k n) (v : Fin n → ℝ), (∑ x, v x) = 0 → (∀ x, |v x| ≤ 1)
    → (∑ i, (-(∑ x, ∑ y, v x * v y * |((R.pos i x).val:ℝ) - (R.pos i y).val|))) ≤ 2 * (((∑ x : Fin
    n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |((R.pos i x).val:ℚ) - (R.pos i y).val|) -
    k*((n:ℚ)+1)/3| else 0) : ℚ) : ℝ) + (k:ℝ)*((n:ℝ)+1)/3 * ∑ x, (v x)^2

/-- Proof: `LatinFloor.wave_zero`. -/
def claim_wave_zero : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → (∑ i ∈ Finset.range n, Real.cos ((Real.pi/n) * i + (Real.pi/n)/2)) = 0

/-- Proof: `LatinFloor.wave_norm`. -/
def claim_wave_norm : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → (∑ i ∈ Finset.range n, (Real.cos ((Real.pi/n) * i + (Real.pi/n)/2))^2) =
    (n:ℝ)/2

/-- Proof: `LatinFloor.wave_prefix`. -/
def claim_wave_prefix : Prop :=
  ∀ n j : ℕ, 2 * Real.sin ((Real.pi/n)/2) * (∑ i ∈ Finset.range j, Real.cos ((Real.pi/n) * i +
    (Real.pi/n)/2)) = Real.sin (Real.pi/n*j)

/-- Proof: `LatinFloor.sine_norm`. -/
def claim_sine_norm : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → (∑ i ∈ Finset.range n, Real.sin (Real.pi/n*i)^2) = (n:ℝ)/2

/-- Proof: `LatinFloor.first_energy`. -/
def claim_first_energy : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ p : Equiv.Perm (Fin n), (n:ℝ)^3 / Real.pi^2 ≤ LatinFloor.energy (fun x =>
    Real.cos ((Real.pi/n) * (p x).val + (Real.pi/n)/2)) p

/-- Proof: `LatinFloor.every_row`. -/
def claim_every_row : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ p r : Equiv.Perm (Fin n), (n:ℝ)/4 ≤ LatinFloor.energy (fun x => Real.cos
    ((Real.pi/n) * (p x).val + (Real.pi/n)/2)) r

/-- Proof: `LatinFloor.pi_control`. -/
def claim_pi_control : Prop :=
  (25:ℝ)/8 < Real.pi ∧ Real.pi < (63:ℝ)/20

/-- Proof: `LatinFloor.cutoff_control`. -/
def claim_cutoff_control : Prop :=
  (3:ℝ)/5 < 6/Real.pi^2 ∧ 6/Real.pi^2 < (59:ℝ)/96

/-- Proof: `LatinFloor.rounding_control`. -/
def claim_rounding_control : Prop :=
  ⌊(3:ℝ)/5*24⌋₊ = 14 ∧ ⌈(3:ℝ)/5*24⌉₊ = 15 ∧
         ⌊6/Real.pi^2*24⌋₊ = 14 ∧ 6/Real.pi^2*24 < 15 ∧
         0 < (24:ℝ)^3/12*(6/Real.pi^2 - 14/24) + 24*(14-3)/24 ∧
         (24:ℝ)^3/12*(6/Real.pi^2 - 15/24) + 24*(15-3)/24 < 0

/-- Proof: `LatinFloor.width_twenty_four`. -/
def claim_width_twenty_four : Prop :=
  (24:ℤ)^3 - 24 - 2*14*24*25 < 0 ∧
         (∀ R : LatinRectangle.Rectangle 14 24, (6:ℝ) ≤ (LatinRectangle.imbalance R:ℝ)) ∧
         Nonempty (LatinRectangle.Rectangle 14 24) ∧ Nonempty (LatinRectangle.Rectangle 15 24)

/-- Proof: `LatinFloor.swap_score`. -/
def claim_swap_score : Prop :=
  LatinRectangle.imbalance LatinFloor.swappedRows = 16/3

/-- Proof: `LatinFloor.factor_two`. -/
def claim_factor_two : Prop :=
  (∑ i, LatinFloor.energy LatinFloor.splitSign
          (LatinFloor.swappedRows.pos i)) - (2:ℝ)*(4+1)/3 * (∑ x, (LatinFloor.splitSign x)^2) =
          2 * (LatinRectangle.imbalance LatinFloor.swappedRows:ℝ) ∧
          (LatinRectangle.imbalance LatinFloor.swappedRows:ℝ) <
          2 * (LatinRectangle.imbalance LatinFloor.swappedRows:ℝ)

/-- Proof: `LatinFloor.correction_needed`. -/
def claim_correction_needed : Prop :=
  LatinRectangle.imbalance LatinFloor.singleton = 0 ∧
          (LatinRectangle.imbalance LatinFloor.singleton:ℝ) < (2:ℝ)^3/12 * (6/Real.pi^2-1/2)

/-- Proof: `LatinLimit.fixed_height`. -/
def claim_limit_fixed_height : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 1 / (2 * Real.pi^2) ≤ c ∧ c ≤ 38 ∧ IsGLB {x : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ P :
    Fin k → Equiv.Perm (Fin N), (((∑ u : Fin N, ∑ v : Fin N, if u < v then |(∑ i : Fin k, |((P i
    u).val : ℚ) - (P i v).val|) - k * ((N : ℚ) + 1) / 3| else 0) : ℚ) : ℝ) / (N : ℝ)^3 + (k : ℝ) /
    (N : ℝ) = x} c ∧ ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds c) ∧ ∀ n : ℕ, k ≤ n → (∃ B :
    (Fin k → Equiv.Perm (Fin n)), (∀ j : Fin n, Function.Injective (fun i => B i j)) ∧ (∀ L : (Fin k
    → Equiv.Perm (Fin n)), (∀ j : Fin n, Function.Injective (fun i => L i j)) → (∑ x : Fin n, ∑ y :
    Fin n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k * ((n :
    ℚ) + 1) / 3| else 0) ≤ (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((L i).symm
    x).val : ℚ) - ((L i).symm y).val|) - k * ((n : ℚ) + 1) / 3| else 0)) ∧ (((∑ x : Fin n, ∑ y : Fin
    n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k * ((n : ℚ)
    + 1) / 3| else 0) : ℚ) : ℝ) / (n : ℝ)^3 = f n) ∧ c - (k : ℝ) / (n : ℝ) ≤ f n ∧ f n ≤ c + (k : ℝ)
    / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ) ∧ ∀ N : ℕ, k ≤ N → f n ≤ f N +
    (k : ℝ) / (N : ℝ) + (k : ℝ) / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ)

/-- Proof: `LatinLimit.arbitrary_infimum`. -/
def claim_limit_arbitrary_infimum : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → IsGLB {x : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ P : Fin k → Equiv.Perm (Fin N), (((∑ u : Fin
    N, ∑ v : Fin N, if u < v then |(∑ i : Fin k, |((P i u).val : ℚ) - (P i v).val|) - k * ((N : ℚ) +
    1) / 3| else 0) : ℚ) : ℝ) / (N : ℝ)^3 + (k : ℝ) / (N : ℝ) = x} (LatinLimit.constant k)

/-- Proof: `LatinLimit.latinize`. -/
def claim_limit_latinize : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k → k ≤ n → ∀ P : (Fin k → Equiv.Perm (Fin n)), ∃ R : LatinRectangle.Rectangle k
    n, ∀ i x, |((R.pos i x).val:ℚ) - (P i x).val| ≤ 2*(k:ℚ)

/-- Proof: `LatinLimit.repair_layout`. -/
def claim_limit_repair_layout : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k < n → ∀ P : (Fin k → Equiv.Perm (Fin n)), ∃ R : LatinRectangle.Rectangle k
    n, ∀ i x, |((R.pos i x).val:ℚ) - (P i x).val| ≤ 2*(k:ℚ)

/-- Proof: `LatinLimit.rank_error`. -/
def claim_limit_rank_error : Prop :=
  ∀ {n N s : ℕ} [NeZero N] (P : Equiv.Perm (Fin N)) (x : Fin n), 0 < s → n ≤ s^2 → ((∑ g : (Fin n →
    Fin N), |((LatinGrid.sorted (fun z => (P (g z)).val) x).val:ℚ) - n/(N:ℚ)*((P (g
    x)).val+1/2)|)/(Fintype.card (Fin n → Fin N) : ℚ)) ≤ 1 + n/(N:ℚ)/2 + (s:ℚ)/2

/-- Proof: `LatinLimit.before_mean`. -/
def claim_limit_before_mean : Prop :=
  ∀ {n N : ℕ} (P : Equiv.Perm (Fin N)) (x : Fin n) (p : Fin N) (z : Fin n), ((∑ q : Fin N, if (P
    q).val < (P p).val + (if z < x then 1 else 0) then (1:ℚ) else 0)/(Fintype.card (Fin N):ℚ)) =
    (((P p).val:ℚ) + Nat.cast (R:=ℚ) (if z < x then (1:ℕ) else 0))/N

/-- Proof: `LatinLimit.quarter`. -/
def claim_limit_quarter : Prop :=
  ∀ {N : ℕ} [NeZero N] (f : Fin N → ℚ), (∀ q, f q = 0 ∨ f q = 1) → LatinGrid.variance f ≤ (1/2:ℚ)^2

/-- Proof: `LatinLimit.drawn_total`. -/
def claim_limit_drawn_total : Prop :=
  ∀ {k N : ℕ} [NeZero N] (P : (Fin k → Equiv.Perm (Fin N))) (n : ℕ), ((∑ g : (Fin n → Fin N), ∑ x :
    Fin n, ∑ y : Fin n, if x = y then 0 else |(∑ i : Fin k, |((P i (g x)).val:ℚ) - (P i (g y)).val|)
    - k*((N:ℚ)+1)/3|)/(Fintype.card (Fin n → Fin N) : ℚ)) = n*((n:ℚ)-1)*(2*(∑ u : Fin N, ∑ v : Fin
    N, if u < v then |(∑ i : Fin k, |((P i u).val:ℚ) - (P i v).val|) - k*((N:ℚ)+1)/3| else
    0)/(N:ℚ)^2 + (k*((N:ℚ)+1)/3)/N)

/-- Proof: `LatinLimit.finite_rational`. -/
def claim_limit_finite_rational : Prop :=
  ∀ {n N k s : ℕ}, 2 ≤ k → k ≤ n → 0 < N → ∀ P : (Fin k → Equiv.Perm (Fin N)), 0 < s → n ≤ s^2 → ∃ B
    : LatinRectangle.Rectangle k n, (∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin k, |((B.pos
    i u).val:ℚ) - (B.pos i v).val|) - k*((n:ℚ)+1)/3| else 0)/(n:ℚ)^3 ≤ (∑ u : Fin N, ∑ v : Fin N, if
    u < v then |(∑ i : Fin k, |((P i u).val:ℚ) - (P i v).val|) - k*((N:ℚ)+1)/3| else 0)/(N:ℚ)^3 +
    k*((s:ℚ)+4*k+3)/(2*n) + k/(N:ℚ)

/-- Proof: `LatinLimit.against_layout`. -/
def claim_limit_against_layout : Prop :=
  ∀ {k n N : ℕ}, 2 ≤ k → k ≤ n → 0 < N → ∀ P : (Fin k → Equiv.Perm (Fin N)), LatinLimit.value k n ≤
    (((∑ u : Fin N, ∑ v : Fin N, if u < v then |(∑ i : Fin k, |((P i u).val:ℚ) - (P i v).val|) -
    k*((N:ℚ)+1)/3| else 0):ℚ):ℝ)/(N:ℝ)^3 + k/(N:ℝ) + (k/(2*Real.sqrt (n:ℝ)) + k*(2*(k:ℝ)+2)/n)

/-- Proof: `LatinLimit.parent_witness`. -/
def claim_limit_parent_witness : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ {N : ℕ}, 0 < N → ∀ P : (Fin k → Equiv.Perm (Fin N)), LatinLimit.constant k ≤
    (((∑ u : Fin N, ∑ v : Fin N, if u < v then |(∑ i : Fin k, |((P i u).val:ℚ) - (P i v).val|) -
    k*((N:ℚ)+1)/3| else 0):ℚ):ℝ)/(N:ℝ)^3 + k/(N:ℝ)

/-- Proof: `LatinLimit.minimizer`. -/
def claim_limit_minimizer : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k ≤ n → ∃ B : LatinRectangle.Rectangle k n, (∀ R : LatinRectangle.Rectangle k
    n, (∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin k, |((B.pos i u).val:ℚ) - (B.pos i
    v).val|) - k*((n:ℚ)+1)/3| else 0) ≤ (∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin k,
    |((R.pos i u).val:ℚ) - (R.pos i v).val|) - k*((n:ℚ)+1)/3| else 0)) ∧ (((∑ u : Fin n, ∑ v : Fin
    n, if u < v then |(∑ i : Fin k, |((B.pos i u).val:ℚ) - (B.pos i v).val|) - k*((n:ℚ)+1)/3| else
    0):ℚ):ℝ)/(n:ℝ)^3 = LatinLimit.value k n

/-- Proof: `LatinLimit.comparison`. -/
def claim_limit_comparison : Prop :=
  ∀ {k n N : ℕ}, 2 ≤ k → k ≤ n → k ≤ N → LatinLimit.value k n ≤ LatinLimit.value k N + k/(N:ℝ) +
    (k/(2*Real.sqrt (n:ℝ)) + k*(2*(k:ℝ)+2)/n)

/-- Proof: `LatinLimit.sandwich`. -/
def claim_limit_sandwich : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k ≤ n → LatinLimit.constant k - k/(n:ℝ) ≤ LatinLimit.value k n ∧
    LatinLimit.value k n ≤ LatinLimit.constant k + (k/(2*Real.sqrt (n:ℝ)) + k*(2*(k:ℝ)+2)/n)

/-- Proof: `LatinLimit.converges`. -/
def claim_limit_converges : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → Filter.Tendsto (LatinLimit.value k) Filter.atTop (nhds (LatinLimit.constant k))

/-- Proof: `LatinLimit.lower_constant`. -/
def claim_limit_lower_constant : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → 1/(2*Real.pi^2) ≤ LatinLimit.constant k

/-- Proof: `LatinLimit.upper_constant`. -/
def claim_limit_upper_constant : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → LatinLimit.constant k ≤ 38

/-- Proof: `LatinLimit.tiny_score`. -/
def claim_limit_tiny_score : Prop :=
  LatinRectangle.imbalance LatinLimit.tiny = 4/3

/-- Proof: `LatinLimit.wrong_width`. -/
def claim_limit_wrong_width : Prop :=
  ∀ n : ℕ, 4000000 ≤ n → LatinLimit.value 2 3 + 2/(n:ℝ) + (2:ℝ)/(2*Real.sqrt (n:ℝ)) + 12/(n:ℝ) <
    LatinLimit.value 2 n

/-- Proof: `LatinLimit.entries_floor`. -/
def claim_track_entries_floor : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → 0 < n → ∀ L : (Fin k → Equiv.Perm (Fin n)), LatinLimit.constant k - (k : ℝ) /
    (n : ℝ) ≤ (((∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((L i).symm x).val : ℚ) -
    ((L i).symm y).val|) - k * ((n : ℚ) + 1) / 3| else 0) : ℚ) : ℝ) / (n : ℝ)^3

/-- Proof: `LatinLimit.rows_best`. -/
def claim_track_rows_best : Prop :=
  ∀ (k n : ℕ), ∃ B : (Fin k → Equiv.Perm (Fin n)), (∀ L : (Fin k → Equiv.Perm (Fin n)), (∑ x : Fin
    n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) -
    k * ((n : ℚ) + 1) / 3| else 0) ≤ (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((L
    i).symm x).val : ℚ) - ((L i).symm y).val|) - k * ((n : ℚ) + 1) / 3| else 0)) ∧ (((∑ x : Fin n, ∑
    y : Fin n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k *
    ((n : ℚ) + 1) / 3| else 0) : ℚ) : ℝ) / (n : ℝ)^3 = LatinLimit.rowsValue k n

/-- Proof: `LatinLimit.row_comparison`. -/
def claim_track_row_comparison : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k ≤ n → LatinLimit.constant k - (k : ℝ) / (n : ℝ) ≤ LatinLimit.rowsValue k n
    ∧ LatinLimit.rowsValue k n ≤ LatinLimit.value k n ∧ LatinLimit.value k n ≤ LatinLimit.constant k
    + ((k : ℝ) / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ))

/-- Proof: `LatinLimit.moving_height`. -/
def claim_track_moving_height : Prop :=
  ∀ K : ℕ → ℕ, Filter.Eventually (fun n : ℕ => 2 ≤ K n ∧ K n ≤ n) Filter.atTop → Filter.Tendsto (fun
    n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) → Filter.Tendsto (fun n : ℕ =>
    LatinLimit.value (K n) n - LatinLimit.constant (K n)) Filter.atTop (nhds 0) ∧ Filter.Tendsto
    (fun n : ℕ => LatinLimit.rowsValue (K n) n - LatinLimit.constant (K n)) Filter.atTop (nhds 0)

/-- Proof: `LatinLimit.moving_decay`. -/
def claim_track_moving_decay : Prop :=
  ∀ K : ℕ → ℕ, Filter.Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n : ℕ => (K n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun n
    : ℕ => (K n : ℝ) / (2 * Real.sqrt (n : ℝ)) + (K n : ℝ) * (2 * (K n : ℝ) + 2) / (n : ℝ))
    Filter.atTop (nhds 0)

/-- Proof: `LatinLimit.uncorrected_fails`. -/
def claim_track_uncorrected_fails : Prop :=
  LatinLimit.rowsValue 2 2 < LatinLimit.constant 2

/-- Proof: `LatinMedian.cutEnergy_lower`. -/
def claim_median_cut_energy : Prop :=
  ∀ n : ℕ, (n : ℝ) * ((n : ℝ)^2 - 1) / 6 ≤ 2 * ∑ k ∈ Finset.range n, (∑ i : Fin n, if i.val < k then
    LatinMedian.w n i else 0)^2

/-- Proof: `LatinMedian.finite_lower_bound`. -/
def claim_median_finite : Prop :=
  ∀ {k n : ℕ}, 0 < k → ∀ R : LatinRectangle.Rectangle k n, (n : ℝ)^3 - n - 2 * k * n * ((n : ℝ) + 1)
    ≤ 12 * (((∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin k, |((R.pos i u).val : ℚ) - (R.pos
    i v).val|) - k * ((n : ℚ) + 1) / 3| else 0) : ℚ) : ℝ)

/-- Proof: `LatinLimit.twelfth_minimum`. -/
def claim_median_minimum : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k ≤ n → (1 : ℝ) / 12 ≤ LatinLimit.value k n + (k : ℝ) / (n : ℝ)

/-- Proof: `LatinLimit.twelfth`. -/
def claim_median_constant : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → (1 : ℝ) / 12 ≤ LatinLimit.constant k

/-- Proof: `LatinLimit.twelfth_layout`. -/
def claim_median_layout : Prop :=
  ∀ {k N : ℕ}, 2 ≤ k → 0 < N → ∀ P : Fin k → Equiv.Perm (Fin N), (1 : ℝ) / 12 ≤ (((∑ u : Fin N, ∑ v
    : Fin N, if u < v then |(∑ i : Fin k, |((P i u).val : ℚ) - (P i v).val|) - k * ((N : ℚ) + 1) /
    3| else 0) : ℚ) : ℝ) / (N : ℝ)^3 + (k : ℝ) / (N : ℝ)

/-- Proof: `LatinLimit.fixed_twelfth`. -/
def claim_median_fixed_height : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 1 / 12 ≤ c ∧ c ≤ 38 ∧ IsGLB {x : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ P : Fin k →
    Equiv.Perm (Fin N), (((∑ u : Fin N, ∑ v : Fin N, if u < v then |(∑ i : Fin k, |((P i u).val : ℚ)
    - (P i v).val|) - k * ((N : ℚ) + 1) / 3| else 0) : ℚ) : ℝ) / (N : ℝ)^3 + (k : ℝ) / (N : ℝ) = x}
    c ∧ ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds c) ∧ ∀ n : ℕ, k ≤ n → (∃ B : (Fin k →
    Equiv.Perm (Fin n)), (∀ j : Fin n, Function.Injective (fun i => B i j)) ∧ (∀ L : (Fin k →
    Equiv.Perm (Fin n)), (∀ j : Fin n, Function.Injective (fun i => L i j)) → (∑ x : Fin n, ∑ y :
    Fin n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k * ((n :
    ℚ) + 1) / 3| else 0) ≤ (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((L i).symm
    x).val : ℚ) - ((L i).symm y).val|) - k * ((n : ℚ) + 1) / 3| else 0)) ∧ (((∑ x : Fin n, ∑ y : Fin
    n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k * ((n : ℚ)
    + 1) / 3| else 0) : ℚ) : ℝ) / (n : ℝ)^3 = f n) ∧ c - (k : ℝ) / (n : ℝ) ≤ f n ∧ f n ≤ c + (k : ℝ)
    / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ) ∧ ∀ N : ℕ, k ≤ N → f n ≤ f N +
    (k : ℝ) / (N : ℝ) + (k : ℝ) / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ)

/-- Proof: `LatinGrid.Strip.assignment`. -/
def claim_strip_assignment : Prop :=
  ∀ {k n q s : ℕ} (g : LatinGrid.Strip n (LatinGrid.width q s)) (P : Fin k → Equiv.Perm (Fin n)),
    LatinGrid.Sparse s P → 0 < s → n ≤ s^2 → 2 ≤ q → 2 ≤ k → q*k ≤ (q-1)*(n-1) → ∃ u : Fin k → Fin
    (2*(LatinGrid.width q s)), (∀ (d : g.Idx) (i : Fin k), (Finset.univ.filter (fun x => g.land (u
    i) (P i x) = d)).card = g.len d) ∧ (∀ (d : g.Idx) (x : Fin n), (Finset.univ.filter (fun i =>
    g.land (u i) (P i x) = d)).card ≤ g.len d) ∧ (∀ i x, |g.center (g.land (u i) (P i x)) - ((P i
    x).val : ℚ)| ≤ 2*(LatinGrid.width q s : ℚ)) ∧ (∑ x : Fin n, ∑ y : Fin n, |∑ i : Fin k, (if P i x
    < P i y then (-1 : ℚ) else 1) * (g.center (g.land (u i) (P i x)) - ((P i x).val : ℚ))|) ≤
    4*(n:ℚ)^2*s*(LatinGrid.width q s) + 24*k*n*(LatinGrid.width q s : ℚ)^2

end RefereeStatement
