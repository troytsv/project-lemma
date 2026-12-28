module

public import Lemma039.PrimeWidths
public import Lemma039.Orders
public import Lemma039.EulerDensity
public import Lemma039.Normalization

@[expose] public section

open LatinPhase LatinRectangle
noncomputable section
namespace LatinSelect

/-- Choose a *single* pair m,C before seeing p. No coprimality or
primality assumption is made on the representation u/v. -/
theorem rational_classes {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : cutoff < (u:ℝ)/v) (M : ℕ) :
    ∃ m C : ℕ, 2 ≤ m ∧ M ≤ m ∧ u^2 ∣ m ∧
      B m < C ∧ C < m^2 ∧ B m * v = C * u := by
  obtain ⟨m,hm,hM,hd,_,_,hs⟩ :=
    select_modulus u hu M _ (sub_pos.mpr ha)
  rw [add_sub_cancel] at hs
  have hm' : 0 < m := by omega
  have hv := hu.trans huv
  have hs' := (div_lt_div_iff₀ (show (0:ℝ) < ((m^2:ℕ):ℝ) by positivity)
    (show (0:ℝ) < v by positivity)).mp hs
  rw [mul_comm (u:ℝ)] at hs'
  obtain ⟨C,hb,hc,he⟩ := choose_count hm' hu huv hd (by exact_mod_cast hs')
  exact ⟨m,C,hm,hM,hd,hb,hc,he⟩

/-- The exact ray keeps the stronger restriction rate. The choice of
    modulus, class count and rate constant is independent of the prime. -/
theorem fixed_ray (h : RestrictionRate) {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : cutoff < (u:ℝ)/v) :
    ∃ m C : ℕ, 2 ≤ m ∧ B m < C ∧ C < m^2 ∧ B m * v = C * u ∧
      ∃ K : ℝ, 0 < K ∧ ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
        let k := B m * ((p-1)/2)
        let n := C * ((p-1)/2)
        5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ k * v = n * u ∧
        ∃ L : Rectangle k n,
          (imbalance L:ℝ) ≤ K * (n:ℝ)^2 * Real.sqrt n * (Real.log n)^4 := by
  obtain ⟨m,C,hm,_,_,hb,hc,he⟩ := rational_classes hu huv ha 2
  obtain ⟨K,hK,P,hP⟩ := h m hm C hb hc
  refine ⟨m,C,hm,hb,hc,he,K,hK,max P 5,?_⟩
  intro p hp hpr
  have hp5 : 5 ≤ p := by omega
  obtain ⟨hk,hn,ht,_⟩ := scale_width (B_pos (show 0 < m by omega))
    hb (show 2 ≤ (p-1)/2 by omega)
  refine ⟨hp5,hk,hn,ht,?_,hP p (by omega) hpr hp5⟩
  rw [mul_right_comm (B m), he, mul_right_comm C]

theorem rational_ray (h : RestrictionRate) {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : cutoff < (u:ℝ)/v) (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧ k*v = n*u ∧
      (k:ℝ)/n = (u:ℝ)/v ∧ ∃ L : Rectangle k n, score L < ε := by
  obtain ⟨m,C,_,_,_,_,K,hK,P,hP⟩ := fixed_ray h hu huv ha
  obtain ⟨N₀,h₀⟩ := normalized hK he
  obtain ⟨p,hp,hpr,_,hpN⟩ := late_prime P (max N N₀)
  obtain ⟨_,hk,hn,ht,hr,L,hL⟩ := hP p hp hpr
  have hN := hpN.trans ht
  have hv := hu.trans huv
  have hn' : 0 < C * ((p-1)/2) := by omega
  refine ⟨_,_,(le_max_left _ _).trans hN,hk,hn,hr,?_,L,
    h₀ _ ((le_max_right _ _).trans (hN.trans hn.le)) _ _ hL⟩
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm (u:ℝ)]
  exact_mod_cast hr

end LatinSelect
end
