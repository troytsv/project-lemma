module

public import Lemma039.LatinShortRaw
public import Lemma039.LatinShortMoment
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! The squared residual is measured on the original board. Cauchy is
needed only on the retained board, which has n² ordered pairs. -/
open Finset LatinGrid
noncomputable section
namespace LatinShort
variable {N n k m p : ℕ} {D : Finset (Fin N)} {K C ε : ℝ}

def loss (P : Layout k N) (D : Finset (Fin N)) : ℝ :=
  ∑ x, ∑ y, (residual P D x y:ℝ)^2

theorem retained_cauchy (P : Layout k N) (e : Enum D n) :
    (∑ x, ∑ y, |(residual P D (label e x) (label e y):ℝ)|)^2 ≤ (n:ℝ)^2 * loss P D := by
  let f := fun z : Fin n × Fin n => (residual P D (label e z.1) (label e z.2):ℝ)
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n × Fin n => (1:ℝ))
    (fun z => |f z|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] at a
  rw [sq (n:ℝ)]
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact kept_pairs_le e (fun x y => (residual P D x y:ℝ)^2) (fun _ _ => sq_nonneg _)

/-- A is the cleared-denominator second moment on ordered distinct triples.
The chosen deletion uses raw, unweighted coefficients, including zero endpoints. -/
theorem loss_bound (P : Layout k N) (hk : 0 < k) (hN : 0 < N) (hm : 0 < m) (hp : 0 < p)
    (hK : 0 ≤ K)
    (A : (m:ℝ)*p*moment P ≤ K*N*((N-1:ℕ):ℝ)*((N-2:ℕ):ℝ))
    (balanced : (N:ℝ)*loss P D ≤ C^2*D.card*energy P)
    (budget : (D.card:ℝ)*K ≤ (m:ℝ)*p*ε^2) :
    loss P D ≤ (3*C*k*N*ε)^2 := by
  have b : (0:ℝ) < m*p*N := by positivity
  apply (mul_le_mul_iff_right₀ b).mp
  calc
    _ = (m:ℝ)*p*((N:ℝ)*loss P D) := by ring
    _ ≤ (m:ℝ)*p*(C^2*D.card*energy P) :=
      mul_le_mul_of_nonneg_left balanced (by positivity)
    _ = C^2*D.card*((m:ℝ)*p*energy P) := by ring
    _ ≤ C^2*D.card*(9*(k:ℝ)^2*(N:ℝ)^3*K) :=
      mul_le_mul_of_nonneg_left (energy_A P hk hK A) (by positivity)
    _ = (9*C^2*k^2*N^3)*((D.card:ℝ)*K) := by ring
    _ ≤ (9*C^2*k^2*N^3)*((m:ℝ)*p*ε^2) :=
      mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring

/-- Direct score estimate conditional on a bound for one specified set.
The old error is charged once on all old pairs. -/
theorem raw_loss (P : Layout k N) (e : Enum D n)
    {b : ℝ} (hb : 0 ≤ b) (hb' : loss P D ≤ b^2) :
    6 * (raw (shrink P e):ℝ) ≤ n / (N:ℝ) * (6 * (raw P:ℝ)) + (n:ℝ)*b := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (raw_bound P e)
  push_cast at h
  refine h.trans (add_le_add_right ?_ _)
  have m := (retained_cauchy P e).trans
    (mul_le_mul_of_nonneg_left hb' (sq_nonneg (n:ℝ)))
  rw [← mul_pow] at m
  exact le_of_sq_le_sq m (by positivity)

end LatinShort
end
