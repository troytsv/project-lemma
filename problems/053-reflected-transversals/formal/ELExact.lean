import PriceLoad
import ELRank

namespace CriticalJoin.Greedy
open Finset RealPrice Restrict Lift
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]

/-- Exactify loads on W. Delete zeros and copies with empty trace only
after splitting. Every retained set lies inside its own original parent. -/
theorem exactify {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (hx : ∀ a ∈ W, 1 ≤ ∑ i ∈ I, if a ∈ F i then x i else 0) :
    ∃ (J : Finset (ι × List Bool)) (G : ι × List Bool → Finset α) (y : ι × List Bool → ℝ),
      (∀ z ∈ J, z.1 ∈ I ∧ G z ⊆ F z.1) ∧
      (∀ z ∈ J, 0 < y z ∧ 0 < orig G W z) ∧ ExactLoad J G W y ∧
      mass J y ≤ mass I x ∧ rank I F W ≤ rank J G W := by
  obtain ⟨J, G, y, link, hy, moments, ex, _⟩ := split_family nn hx
  have eq : mass J y = mass I x := by
    simpa [mass] using moments (fun _ => 1)
  obtain ⟨P, sub, good, px, le⟩ := trim_family hy ex
  have parent : ∀ z ∈ P, z.1 ∈ I ∧ G z ⊆ F z.1 := fun z hz => link z (sub hz)
  exact ⟨P, G, y, parent, good, px, le.trans eq.le, transfer_rank parent px⟩

/-- The exact-load inequality on a single fixed ID type suffices. -/
theorem lift21
    (law : ∀ {J : Finset (ι × List Bool)} {G : ι × List Bool → Finset α}
      {U : Finset α} {y : ι × List Bool → ℝ}, (∀ j ∈ J, 0 ≤ y j) → ExactLoad J G U y →
      21 * (rank J G U : ℝ) ≤ 20 * mass J y + 4 * (U.card : ℝ))
    {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}
    (nn : ∀ i ∈ I, 0 ≤ x i)
    (hx : ∀ a ∈ W, 1 ≤ ∑ i ∈ I, if a ∈ F i then x i else 0) :
    21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ) := by
  obtain ⟨J, G, y, _, good, ex, le, ranks⟩ := exactify nn hx
  calc
    21 * (rank I F W : ℝ) ≤ 21 * (rank J G W : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ranks) (by norm_num)
    _ ≤ 20 * mass J y + 4 * (W.card : ℝ) := law (fun z hz => (good z hz).1.le) ex
    _ ≤ 20 * mass I x + 4 * (W.card : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left le (by norm_num)) le_rfl

end CriticalJoin.Greedy
