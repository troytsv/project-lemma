import Mixture

open Finset LatinPhase

noncomputable section
namespace LatinCalibration.Literal

universe u
variable {E : Type u} [Fintype E] {m : ℕ} [NeZero m]

/-- Each occurrence of a tied key, including the queried one, contributes half. -/
def halfRank {p : ℕ} [Fact p.Prime] (z : E → H m) (f : E → ℝ → ℝ)
    (b : H m) (a : E) (s : ZMod p) : ℝ :=
  let v := f a (folded (arg s + theta b (z a)))
  (∑ c : E, ∑ t ∈ LatinPhase.star p,
    let u := f c (folded (arg t + theta b (z c)))
    if u < v then (1 : ℝ) else if u = v then 1 / 2 else 0) /
      ((Fintype.card E : ℝ) * ((p : ℝ) - 1))

/-- Formula (6) for each candidate, without averaging over the common draw. -/
def Midpoint (p : ℕ) [Fact p.Prime] (z : E → H m) (G : E → ℝ → ℝ)
    (g : E × Bool → E → ℝ → ℝ) : Prop :=
  let R := Fintype.card E
  let J := Nat.sqrt (R - 1) + 1
  let N := 15 * R
  let K := 8 * R * J ^ 3
  let ε : ℝ := 1 / ((Nat.sqrt (p - 2) : ℝ) + 1)
  ∀ (i : E × Bool) (b : H m), b ∈ L m → ∀ (a : E) (s : ZMod p),
    s ∈ LatinPhase.star p →
    let u := folded (arg s + theta b (z a))
    |halfRank z (g i) b a s - (u - ε * G a u)| ≤
      ((5 + K * (K + 32 * N) + 32 * N : ℕ) : ℝ) / ((p : ℝ) - 1)

/-- Formula (7). The weights precede both class quantifiers. The two ranks
    use the same choice i, with independently summed nonzero s and t. -/
def Pairwise [DecidableEq E] (p : ℕ) [Fact p.Prime] (τ : E → E) (z : E → H m)
    (g : E × Bool → E → ℝ → ℝ) : Prop :=
  let R := Fintype.card E
  let J := Nat.sqrt (R - 1) + 1
  let N := 15 * R
  let K := 8 * R * J ^ 3
  let A := 14 + 32 * N
  let price := 2 * A * (2 * K + A) + 2
  let ε : ℝ := 1 / ((Nat.sqrt (p - 2) : ℝ) + 1)
  let d : ℝ := (p : ℝ) - 1
  ∃ w : E × Bool → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ a c : E,
      let P := ((if a = c then (1 : ℝ) else 0) +
                (if a = τ c then (1 : ℝ) else 0)) / 2 - 1 / (R : ℝ)
      |(∑ b ∈ L m,
          (∑ s ∈ LatinPhase.star p, ∑ t ∈ LatinPhase.star p,
            ∑ i : E × Bool, w i * |halfRank z (g i) b a s - halfRank z (g i) b c t|) /
            d ^ 2) / (B m : ℝ) - (1 / 3 - 2 * P / (3 * d))| ≤
        (price : ℝ) * ε / d

/-- Raw joint conclusion for (6) and (7), with no distinctness or
    injectivity premise on the two labels or their phase assignment. -/
def Contract : Prop :=
  ∀ (E : Type u) [Fintype E] [Nonempty E] [DecidableEq E]
    (m p : ℕ) [NeZero m] [Fact p.Prime] (τ : E → E) (z : E → H m),
    Function.Involutive τ → (∀ a, z (τ a) = -z a) →
    let R := Fintype.card E
    let J := Nat.sqrt (R - 1) + 1
    let N := 15 * R
    let K := 8 * R * J ^ 3
    (2 * (K + 32 * N)) ^ 2 ≤ p - 1 →
    ∃ (G : E → ℝ → ℝ) (g : E × Bool → E → ℝ → ℝ),
      (∀ i a, g i (τ a) = g i a) ∧ Midpoint p z G g ∧ Pairwise p τ z g

end LatinCalibration.Literal
end
