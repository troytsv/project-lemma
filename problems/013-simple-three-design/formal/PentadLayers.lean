import DisjointPair

namespace Design16.PentadPilot

open Finset
open Design16.FourthOrder (Points)

/-- The physical blocks meeting K in exactly j points. -/
def layer (F : Finset Points) (K : Points) (j : ℕ) : Finset Points :=
  F.filter (fun B => (K ∩ B).card = j)

/-- The top pentad layer is precisely the family of blocks through K. -/
theorem layer_five_eq_through (F : Finset Points) (K : Points) (hk : K.card = 5) :
    layer F K 5 = F.filter (K ⊆ ·) := by
  ext B
  simp only [layer, mem_filter]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h
    have eq : K ∩ B = K :=
      eq_of_subset_of_card_le inter_subset_left (by rw [h, hk])
    exact inter_eq_left.mp eq
  · intro h
    rw [inter_eq_left.mpr h, hk]

/-- The binomial moments determine all six physical layers of a tripled pentad. -/
theorem layer_profile (F : Finset Points) (K : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    (layer F K 0).card = 7 ∧ (layer F K 1).card = 0 ∧
    (layer F K 2).card = 50 ∧ (layer F K 3).card = 20 ∧
    (layer F K 4).card = 0 ∧ (layer F K 5).card = 3 := by
  classical
  have mapsTo (B : Points) (_ : B ∈ F) : (K ∩ B).card ∈ range 6 := by
    have le := card_le_card (inter_subset_left (s₁ := K) (s₂ := B))
    exact mem_range.mpr (by omega)
  have fibers (f : ℕ → ℕ) :
      (∑ j ∈ range 6, (layer F K j).card * f j) = ∑ B ∈ F, f (K ∩ B).card := by
    simpa [layer] using sum_fiberwise_of_maps_to' (s := F) (t := range 6)
      (g := fun B => (K ∩ B).card) mapsTo f
  have moment (j : ℕ) (hj : j ≤ 3) :
      (∑ B ∈ F, (K ∩ B).card.choose j) = (5 : ℕ).choose j * FourthOrder.multiplicity j := by
    simpa [inter_comm, hk] using
      Design16.DisjointPair.mixed_moment F sz bal K ∅ (by simp) j 0 (by simpa using hj)
  have m0 := (fibers (fun i => i.choose 0)).trans (moment 0 (by decide))
  have m1 := (fibers (fun i => i.choose 1)).trans (moment 1 (by decide))
  have m2 := (fibers (fun i => i.choose 2)).trans (moment 2 (by decide))
  have m3 := (fibers (fun i => i.choose 3)).trans (moment 3 (by decide))
  have top : 3 ≤ (layer F K 5).card := by rwa [layer_five_eq_through F K hk]
  simp [sum_range_succ, FourthOrder.multiplicity, Nat.choose] at m0 m1 m2 m3
  omega

end Design16.PentadPilot
