import ShiftedPhysical
import EndpointKernel
import ShiftedRate
import Interval011

open LatinRectangle
namespace LatinTail

theorem shifted_finite_bound : ShiftedFiniteBound := by
  intro n h k L hhalf hn ht
  have physical := physical_shifted_tail L h k ht
  have penalty := endpoint_penalty (L.pos 0) (L.pos 1) h k hhalf hn
  have tail := tail_total (L.pos 1) h
  have median := LatinMedian.cutEnergy_lower n
  unfold center at physical
  push_cast at physical
  dsimp only
  linarith

theorem shifted_interval_eventual (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ L : Rectangle 2 n, (2999/32400 - ε)*(n:ℚ)^3 ≤ imbalance L) ∧
      (∃ L : Rectangle 2 n, imbalance L ≤ (256/2187 + ε)*(n:ℚ)^3) := by
  obtain ⟨a,ha⟩ := two_row_shifted_eventual shifted_finite_bound ε hε
  obtain ⟨b,hb⟩ := two_row_interval_eventual ε hε
  exact ⟨max a b, fun n hn => ⟨ha n ((le_max_left _ _).trans hn),
    (hb n ((le_max_right _ _).trans hn)).2⟩⟩

end LatinTail
