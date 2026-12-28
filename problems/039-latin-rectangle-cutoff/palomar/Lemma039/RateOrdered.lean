module

public import Lemma039.RatePhysical

@[expose] public section

open Finset LatinPhase LatinCalibration LatinRectangle
noncomputable section
namespace LatinBridge

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E] {m : ℕ} [NeZero m]

/-- A single finite ordered raw witness suffices with its *own* score comparison.
No uniformity across labels, ties, laws or enumeration choices is used. -/
theorem one_array {p k n s : ℕ} [Fact p.Prime]
    (h : B m < Fintype.card E) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (g : Ready E p n s δ) {τ : E → E} (ht : Function.Involutive τ)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a)
    {T : Finset (ZMod p)} (hT : Transversal T) (r : Fin k ≃ ↥(rows m T))
    (c : Fin n ≃ ↥(symbols E T)) {J : ℝ} (witness : RawAt τ z r c (J + δ/3)) :
    ∃ R : Rectangle k n, LatinSelect.score R ≤ J + δ := by
  have hr := Fintype.card_congr r
  have hc := Fintype.card_congr c
  rw [Fintype.card_fin,Fintype.card_coe,row_count] at hr
  rw [Fintype.card_fin,Fintype.card_coe,symbol_count] at hc
  have hk : k ≤ n := by rw [hr,hc]; exact Nat.mul_le_mul_right _ h.le
  obtain ⟨draw,P,order,pay⟩ := witness
  rw [add_assoc] at pay
  obtain ⟨R,_,hR⟩ := physical (J:=J+δ/3) h g hk hd hd1 ht z neg hT r c draw P order pay
  exact ⟨R,by linarith only [hR]⟩

/-- Direct consumer of the ordered-array statement. Only the input brings
in aliasPrice. The larger constant from midPrice is used in the draw term. -/
theorem ordered_score (h : B m < Fintype.card E) (incoming : OrderedInput E m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → 5 ≤ p →
    ∀ τ : E → E, Function.Involutive τ → ∀ z : E → H m, (∀ a, z (τ a) = -z a) →
    ∃ R : Rectangle (B m*((p-1)/2)) (Fintype.card E*((p-1)/2)),
      LatinSelect.score R ≤ LatinLaw.aliasPrice z + ε := by
  let δ := min 1 ε
  have hd : 0 < δ := lt_min zero_lt_one he
  obtain ⟨M,hM⟩ := incoming (δ/3) (by positivity)
  obtain ⟨N,hN⟩ := choose_scale E hd
  refine ⟨max N M,fun p _ hp h5 τ ht z neg => ?_⟩
  obtain ⟨T,hT⟩ := exists_transversal h5
  have hC : (1:ℝ) ≤ Fintype.card E := by
    exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)
  have hn : width p ≤ 2*((symbols E T).card:ℝ) := by
    rw [hT.symbol_count]
    exact le_mul_of_one_le_left (width_pos (by omega : 1 < p)).le hC
  obtain ⟨s,g⟩ := hN p (by omega) _ hn
  let r : Fin (rows m T).card ≃ ↥(rows m T) := Fintype.equivOfCardEq (by simp)
  let c : Fin (symbols E T).card ≃ ↥(symbols E T) := Fintype.equivOfCardEq (by simp)
  have draw := hM p (by omega) h5 g.field τ ht z neg T hT _ _ r c
  have x := one_array h hd (min_le_left _ _) g ht z neg hT r c draw
  have ht' : T.card = (p-1)/2 := by have := hT.card; omega
  rw [row_count,symbol_count,ht'] at x
  obtain ⟨R,hR⟩ := x
  exact ⟨R,hR.trans (add_le_add_right (min_le_right 1 ε) _)⟩

end LatinBridge
end
