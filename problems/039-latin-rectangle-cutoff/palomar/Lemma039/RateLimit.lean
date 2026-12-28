module

public import Lemma039.RateField

@[expose] public section

open Finset LatinPhase LatinCalibration LatinRectangle
noncomputable section
namespace LatinBridge

/-- Choose the phases before the tolerance and the prime. The estimates
apply at every sufficiently large prime, not only on a subsequence. -/
theorem fixed_classes {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {S : Finset (H m)} (hs : Stable Neg.neg S) (finite : Paired hs)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 5 ≤ p →
      ∃ R : Rectangle (B m * ((p-1)/2)) ((m^2+S.card)*((p-1)/2)),
        LatinSelect.score R ≤ 2*(B m:ℝ)*S.card/(3*((m^2+S.card:ℕ):ℝ)^2) + ε := by
  let δ := min 1 ε
  have hd : 0 < δ := lt_min zero_lt_one he
  obtain ⟨K,hK,N₀,h₀⟩ := finite
  obtain ⟨N₁,h₁⟩ := population_tail m (Copies S) hK hd
  obtain ⟨N₂,h₂⟩ := choose_scale (Copies S) hd
  obtain ⟨N₃,h₃⟩ := after_width (cutoff (Copies S))
  refine ⟨max (max N₀ N₁) (max N₂ N₃),fun p hP hp h5 => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨μ,hfit,T,hT,r,c,sample⟩ := h₀ p (by omega) h5 (h₃ p (by omega))
  have hC : (1:ℝ) ≤ Fintype.card (Copies S) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Copies S) from Fintype.card_pos)
  have hn : width p ≤ 2*((symbols (Copies S) T).card:ℝ) := by
    rw [hT.symbol_count]
    exact le_mul_of_one_le_left (width_pos hp.one_lt).le hC
  obtain ⟨s,g⟩ := h₂ p (by omega) _ hn
  have hpay := h₁ p (by omega) _ _ (hT.row_count m) hn
  have x := field_score hm hs h5 hT hd (min_le_left _ _) g hpay hfit r c sample
  have ht : T.card = (p-1)/2 := by have := hT.card; omega
  rw [row_count,symbol_count,card_copies,ht] at x
  obtain ⟨R,hR⟩ := x
  exact ⟨R,hR.trans (add_le_add_right (min_le_right 1 ε) _)⟩

/-- Minimal existence version. There need be only one admissible subset
of size D for which a coupled finite input can be supplied. -/
def OneSet : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], 2 ≤ m → ∀ D : ℕ, D ≤ m^2 →
    ∃ S : Finset (H m), S.card = D ∧ ∃ hs : Stable Neg.neg S, Paired hs

theorem two_rate (input : OneSet) :
    ∀ m : ℕ, 2 ≤ m → ∀ D : ℕ, D ≤ m^2 → ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 5 ≤ p →
      ∃ R : Rectangle (B m * ((p-1)/2)) ((m^2+D)*((p-1)/2)),
        LatinSelect.score R ≤ 2*(B m:ℝ)*D/(3*((m^2+D:ℕ):ℝ)^2) + ε := by
  intro m hm D hD ε he
  let : NeZero m := ⟨by omega⟩
  obtain ⟨S,rfl,hs,finite⟩ := input m hm D hD
  exact fixed_classes hm hs finite he

theorem copy_rate (input : OneSet) : LatinSelect.CopyRate := by
  intro m hm D hD ε he
  obtain ⟨P,hP⟩ := two_rate input m hm D hD ε he
  refine ⟨P,fun p hp hpr h5 => ?_⟩
  obtain ⟨R,hR⟩ := hP p hp hpr h5
  refine ⟨R,hR.trans (add_le_add_left ?_ ε)⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
  norm_num

end LatinBridge
end
