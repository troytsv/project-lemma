module

public import Lemma039.LatinRefSlack
public import Lemma039.LatinDiscLimit
public import Lemma039.Population

@[expose] public section

/-! Scalar estimates at a fixed number of classes. The discrepancy bound
is used once, for the mean over regular slopes. -/
open LatinPhase LatinCalibration
noncomputable section
namespace LatinBridge

theorem after_width (A : ℝ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → A ≤ width p := by
  obtain ⟨N,h⟩ := exists_nat_gt (A+1)
  refine ⟨N,fun p hp => ?_⟩
  have h' : (N:ℝ) ≤ p := by exact_mod_cast hp
  unfold width
  linarith

theorem after_square (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → K^2 ≤ η^2 * width p := by
  obtain ⟨N,h⟩ := after_width (K^2/η^2)
  exact ⟨N,fun p hp => (div_le_iff₀' (by positivity)).mp (h p hp)⟩

def charge (E : Type) [Fintype E] : ℝ :=
  totalPrice (lipK E) (marginN E) + 27 + 4*scale (lipK E) (marginN E)

/-- The coefficient 25/d comes from the alias and the exceptional pairs,
including the 5/d part of the individual displacement. -/
theorem population_identity (E : Type) [Fintype E] {p n : ℕ} [Fact p.Prime]
    (hn : 0 < n) (v : ℝ) :
    width p * LatinPhase.allowance p n (near E p) (bill E p) v =
      totalPrice (lipK E) (marginN E) * eps p + 2*width p*v +
      25/width p + 4*eps p * scale (lipK E) (marginN E) + 2/(3*(n:ℝ)) := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  unfold LatinPhase.allowance ordinaryCost sameCost near bill
  field_simp
  ring

theorem population_bound (E : Type) [Fintype E] {p n : ℕ} [Fact p.Prime]
    (hn : width p ≤ 2*(n:ℝ)) (v : ℝ) :
    width p * LatinPhase.allowance p n (near E p) (bill E p) v ≤
      eps p * charge E + 2 * (width p * v) := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hn0 : (0:ℝ) < n := by linarith
  rw [population_identity E (by exact_mod_cast hn0)]
  have hx : 1 / (3*(n:ℝ)) ≤ eps p :=
    (one_div_le_one_div_of_le hw (show width p ≤ 3*(n:ℝ) by linarith)).trans (width_inv p)
  unfold charge
  rw [show (25:ℝ)/width p = 25*(1/width p) by ring,
    show (2:ℝ)/(3*n) = 2*(1/(3*n)) by ring]
  linarith only [hx,width_inv p]

/-- No uniformity in m, E or K is used. k and n can vary with the prime. -/
theorem population_tail (m : ℕ) (E : Type) [Fintype E] {K δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → ∀ k n : ℕ,
      2 * (k:ℝ) = (B m:ℝ)*width p → width p ≤ 2*(n:ℝ) →
      (k:ℝ)/2 * LatinPhase.allowance p n (near E p) (bill E p) (LatinDisc.rate p K) ≤ δ/3 := by
  let y := δ / (3*((B m:ℝ)+1))
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨N,hN⟩ := after_square (charge E) hy
  obtain ⟨M,_,hM⟩ := LatinDisc.tail_rate hK hy
  refine ⟨max N M,fun p _ hp k n hk hn => ?_⟩
  have h := LatinRef.eps_room hy.le (hN p ((le_max_left _ _).trans hp))
  have h' := hM p ((le_max_right _ _).trans hp)
  have h₁ : width p * LatinPhase.allowance p n (near E p) (bill E p) (LatinDisc.rate p K)
      ≤ 3*y := by
    apply (population_bound E hn _).trans
    linarith only [h,h']
  have h₂ : (B m:ℝ)/4 * (3*y) ≤ δ/3 := by
    unfold y
    field_simp
    linarith only [hδ, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (B m)) hδ.le]
  have hk' : (k:ℝ)/2 = (B m:ℝ)/4 * width p := by linarith only [hk]
  rw [hk',mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂

end LatinBridge
end
