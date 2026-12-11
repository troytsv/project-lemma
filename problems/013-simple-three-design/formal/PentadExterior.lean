import PentadLayers

namespace Design16.PentadPilot

open Finset
open Design16.FourthOrder (Points)

/-- The blocks through an exterior set R in layer j of the pentad K. -/
def throughLayer (F : Finset Points) (K R : Points) (j : ℕ) : Finset Points :=
  layer (F.filter (R ⊆ ·)) K j

private theorem choose_full_trace (B R : Points) :
    (B ∩ R).card.choose R.card = if R ⊆ B then 1 else 0 := by
  by_cases h : R ⊆ B
  · rw [inter_eq_right.mpr h, Nat.choose_self]
    simp [h]
  · have hlt : (B ∩ R).card < R.card := by
      by_contra! hle
      exact h (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hle))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp [h]

/-- The mixed binomial moment restricted to blocks containing an exterior set. -/
theorem exterior_layer_moment (F : Finset Points) (K R : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hKR : Disjoint K R) (i : ℕ) (hi : i + R.card ≤ 3) :
    (∑ j ∈ range 6, (throughLayer F K R j).card * j.choose i) =
      (5 : ℕ).choose i * FourthOrder.multiplicity (i + R.card) := by
  classical
  have mapsTo (B : Points) (_ : B ∈ F.filter (R ⊆ ·)) :
      (K ∩ B).card ∈ range 6 := by
    have le := card_le_card (inter_subset_left (s₁ := K) (s₂ := B))
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ B ∈ F.filter (R ⊆ ·), (K ∩ B).card.choose i := by
      simpa [throughLayer, layer] using
        sum_fiberwise_of_maps_to' (s := F.filter (R ⊆ ·)) (t := range 6)
          (g := fun B => (K ∩ B).card) mapsTo (fun j => j.choose i)
    _ = ∑ B ∈ F, (B ∩ K).card.choose i * (B ∩ R).card.choose R.card := by
      rw [sum_filter]
      apply sum_congr rfl
      intro B _
      rw [choose_full_trace]
      by_cases h : R ⊆ B <;> simp [h, inter_comm]
    _ = _ := by
      simpa [hk] using Design16.DisjointPair.mixed_moment F sz bal K R hKR i R.card hi

private theorem throughLayer_card_eq_zero (F : Finset Points) (K R : Points) (j : ℕ)
    (h : (layer F K j).card = 0) : (throughLayer F K R j).card = 0 := by
  have sub : throughLayer F K R j ⊆ layer F K j := by
    intro B hB
    simp only [throughLayer, layer, mem_filter] at hB ⊢
    exact ⟨hB.1.1, hB.2⟩
  have le := card_le_card sub
  omega

/-- The two exterior-pair identities, with a, b, c, s the 2, 3, 0, 5 layer counts. -/
theorem exterior_pair_counts (F : Finset Points) (K P : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hKP : Disjoint K P) (hp : P.card = 2)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    let a := (throughLayer F K P 2).card
    let b := (throughLayer F K P 3).card
    let c := (throughLayer F K P 0).card
    let s := (throughLayer F K P 5).card
    b + 3 + 3 * s = 2 * c ∧ a + b + c + s = 14 := by
  obtain ⟨_, z1, _, _, z4, _⟩ := layer_profile F K sz bal hk through
  have m0 := exterior_layer_moment F K P sz bal hk hKP 0 (by omega)
  have m1 := exterior_layer_moment F K P sz bal hk hKP 1 (by omega)
  simp [sum_range_succ, FourthOrder.multiplicity, Nat.choose, hp,
    throughLayer_card_eq_zero F K P 1 z1, throughLayer_card_eq_zero F K P 4 z4] at m0 m1
  dsimp
  omega

/-- The exterior singleton counts in terms of its top-layer count e. -/
theorem exterior_singleton_counts (F : Finset Points) (K R : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (hKR : Disjoint K R) (hr : R.card = 1)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    let r := (throughLayer F K R 0).card
    let a := (throughLayer F K R 2).card
    let b := (throughLayer F K R 3).card
    let e := (throughLayer F K R 5).card
    r + e = 5 ∧ a = 20 + 5 * e ∧ b + 5 * e = 10 := by
  obtain ⟨_, z1, _, _, z4, _⟩ := layer_profile F K sz bal hk through
  have m0 := exterior_layer_moment F K R sz bal hk hKR 0 (by omega)
  have m1 := exterior_layer_moment F K R sz bal hk hKR 1 (by omega)
  have m2 := exterior_layer_moment F K R sz bal hk hKR 2 (by omega)
  simp [sum_range_succ, FourthOrder.multiplicity, Nat.choose, hr,
    throughLayer_card_eq_zero F K R 1 z1, throughLayer_card_eq_zero F K R 4 z4] at m0 m1 m2
  dsimp
  omega

end Design16.PentadPilot
