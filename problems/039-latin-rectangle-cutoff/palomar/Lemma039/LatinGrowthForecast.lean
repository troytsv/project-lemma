module

public import Lemma039.LatinGrowthScale

@[expose] public section

open LatinSelect
noncomputable section
namespace LatinGrowth

/-- The array, intermediate constants, and both numerical estimates for
    every admissible price. In an application r and H must describe the
    same retained P. Neither (6) nor the construction behind (7) is proved here. -/
def Forecast (a η G : ℝ) (m p q A : ℕ) [Fact p.Prime] : Prop :=
  let k := height m p
  let N := full (classes m a) p
  Stage a (η/2) m p q A ∧
  ∀ n : ℕ, forCeil k a ≤ n → n ≤ forFloor k a →
    ∀ r H : ℝ, 0 ≤ r → r ≤ rawUpper m p (classes m a) →
      0 ≤ H → (m:ℝ)*p*H^2 ≤ G^2*LatinDisc.levels p^2 →
      let Z := estimate p q k N n r H
      Z ≤ 2/3 * max (cutoff-a) 0 + η ∧
        (cutoff < a → (n:ℝ)*Z^256 ≤ constant q G ^ 256)

theorem forecast_at {m p q A : ℕ} [Fact p.Prime] {a η G : ℝ}
    (s : Stage a (η/2) m p q A) (hg : 0 ≤ G)
    (tiny : constant q G * loss m p ≤ η/2) : Forecast a η G m p q A := by
  let : NeZero m := ⟨by have := s.mod_ge; omega⟩
  obtain ⟨U,_,columns⟩ := s.data
  let : Fintype U.E := U.finite
  refine ⟨s,?_⟩
  intro n lo hi r H nn hr hh ht
  have bill := all_terms s.mod_ge s.field s.below s.widths lo hi
    (columns n lo hi) hg hr hh ht
  constructor
  · have price := s.coefficient
    have pos := mul_nonneg (by positivity : (0:ℝ) ≤ 2^96) (loss_pos s.mod_ge p).le
    unfold rawUpper at price
    linarith only [bill,tiny,price,pos]
  · intro gt
    rw [(s.simple gt).2,zero_add] at bill
    exact normalized_rate s.mod_ge s.levels
      (hi.trans (s.widths.full_le.trans (s.widths.old.trans s.top))) (estimate_pos nn hh) bill

theorem forecast_tail {M q : ℕ} {a η : ℝ} (hm : 2 ≤ M) (he : 0 < η)
    (h : ∀ A : ℕ, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime],
      Stage a (η/2) (modulus M p) p q A) :
    ∀ G : ℝ, 0 ≤ G → ∀ A : ℕ, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime],
      Forecast a η G (modulus M p) p q A := by
  intro G hg A
  have cp : 0 < constant q G := by unfold constant; positivity
  obtain ⟨L,u⟩ := loss_threshold (by positivity : 0 < η/2 / constant q G)
  obtain ⟨Q,high⟩ := prime_band M hm L
  obtain ⟨P,hP⟩ := h A
  refine ⟨max P Q,?_⟩
  intro p hp _
  have s := hP p (by omega)
  have v := (high p (by omega)).2.1
  refine forecast_at s hg ?_
  rw [mul_comm]
  exact ((lt_div_iff₀ cp).mp (u _ p s.mod_ge v s.levels)).le

/-- The analytic constant G can be provided after the seed and safety
    parameter. It changes only the late-prime threshold. -/
theorem price (a η : ℝ) (ha : 1/2 ≤ a) (ht : a < 1) (he : 0 < η) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ∀ G : ℝ, 0 ≤ G → ∀ A : ℕ, ∃ P : ℕ,
      ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Forecast a η G (modulus M p) p q A := by
  obtain ⟨M,q,hm,hq,h⟩ := growth ha ht (half_pos he)
  exact ⟨M,q,hm,hq,forecast_tail hm he h⟩

theorem strict_price (a : ℝ) (ha : cutoff < a) (ht : a < 1) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ratio M < a ∧
      ∀ η : ℝ, 0 < η → ∀ G : ℝ, 0 ≤ G → ∀ A : ℕ, ∃ P : ℕ,
        ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Forecast a η G (modulus M p) p q A := by
  obtain ⟨M,q,hm,hq,d,h⟩ := strict_growth ha ht
  exact ⟨M,q,hm,hq,d,fun η he => forecast_tail hm he (h _ (half_pos he))⟩

end LatinGrowth
end
