import Problem004
import TriangleLabels
import RemovalEstimate
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

open scoped Pointwise

namespace SparseTriangle

private theorem difference_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (hd : Function.Injective (fun x : G => x + x))
    (hn : 0 < B.card) (hr : (SparseSpec.reflected B).card ≤ 3 * B.card) :
    (B - B).card ≤ 9 * B.card := by
  let D := B.image fun x => x + x
  have hD : D.card = B.card := Finset.card_image_of_injective B hd
  have reverse : B - D = -(SparseSpec.reflected B) := by
    ext x
    rw [Finset.mem_neg', Finset.mem_sub]
    change (∃ b ∈ B, ∃ d ∈ D, b - d = x) ↔ -x ∈ SparseSpec.reflected B
    constructor
    · rintro ⟨b, hb, _, hd', rfl⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd'
      exact Finset.mem_image.mpr ⟨(c,b), Finset.mem_product.mpr ⟨hc,hb⟩, by dsimp; abel⟩
    · intro hx
      obtain ⟨⟨c,b⟩, hcb, he⟩ := Finset.mem_image.mp hx
      obtain ⟨hc,hb⟩ := Finset.mem_product.mp hcb
      refine ⟨b, hb, c+c, Finset.mem_image_of_mem _ hc, ?_⟩
      change c+c-b = -x at he
      rw [← neg_neg x, ← he]
      abel
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub B D B
  rw [reverse, Finset.card_neg, hD] at h
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ _ := h
    _ ≤ (3 * B.card) * (3 * B.card) := Nat.mul_le_mul hr hr
    _ = 9 * B.card * B.card := by ring

/-- Small reflection growth bounds the cardinality independently of the ambient group. -/
theorem bounded_of_small_reflections {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (hd : Function.Injective (fun x : G => x + x))
    (hn : 0 < B.card) (hf : SparseSpec.progressionFree B)
    (hr : (SparseSpec.reflected B).card ≤ 3 * B.card) : B.card ≤ sizeBound := by
  have hdiff := difference_bound B hd hn hr
  let _ := explicitDisjoint B hd
  let _ := noAccidental B hf
  have leftCard : Fintype.card ↥(vertexLeft B) = B.card :=
    (Fintype.card_coe _).trans (Finset.card_neg B)
  have midCard : Fintype.card ↥(vertexMiddle B) = (B - B).card := Fintype.card_coe _
  have rightCard : Fintype.card ↥(SparseSpec.reflected B) = (SparseSpec.reflected B).card :=
    Fintype.card_coe _
  apply bound_of_indices (indices B) hn (card_indices B)
  · rw [leftCard]
    omega
  · rw [leftCard, midCard, rightCard]
    omega

/-- One prime cutoff works for every admissible cardinality. -/
theorem uniform_prime_expansion :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)), P < p →
      5 ≤ B.card → SparseSpec.progressionFree B → 3 * B.card ≤ (SparseSpec.reflected B).card := by
  refine ⟨6 ^ sizeBound + 2, ?_⟩
  intro p _ B hp hn hf
  by_contra! hr
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    exact (Nat.not_lt_of_ge hle) ((Nat.le_add_left 2 _).trans_lt hp)
  have hd : Function.Injective (fun x : ZMod p => x + x) := by
    intro x y h
    apply mul_left_cancel₀ htwo
    simpa only [two_mul] using h
  have hbound := bounded_of_small_reflections B hd (by omega) hf hr.le
  have he : 6 ^ (B.card - 1) ≤ 6 ^ sizeBound :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.not_lt_of_ge (SparseCritical.prime_reflection_expansion p B hn (by omega) hf)) hr

theorem uniform_excluded_endpoint :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), P < p →
      5 ≤ B.card → A.card + 2 * B.card ≤ p + 1 →
      (SparseSpec.restricted A B).card = A.card + B.card - 2 →
      (SparseSpec.sums A B).card ≠ p - 1 := by
  obtain ⟨P, hP⟩ := uniform_prime_expansion
  refine ⟨P, ?_⟩
  intro p _ A B hp hn hsize hcrit htop
  have ordinary : SparseSpec.sums A B = SparseCritical.ordinarySum A B := by
    ext z
    simp [SparseSpec.sums, SparseCritical.ordinarySum]
    grind
  have restricted : SparseSpec.restricted A B = SparseCritical.restrictedSum A B := by
    ext z
    simp [SparseSpec.restricted, SparseCritical.restrictedSum]
    grind
  rw [ordinary] at htop
  rw [restricted] at hcrit
  obtain ⟨hf, hr⟩ := SparseCritical.top_structure A B hn hcrit hsize htop
  have hs : SparseSpec.progressionFree B := by
    intro a ha d hb hc
    have he : a + (a + d + d) = (a + d) + (a + d) := by abel
    have h := hf a ha (a+d) hb (a+d+d) hc he
    exact add_left_cancel (show a+d = a+0 by simpa using h.symm)
  have reflect : SparseSpec.reflected B = SparseCritical.fullReflections B := by
    ext z
    simp [SparseSpec.reflected, SparseCritical.fullReflections]
    grind
  rw [← reflect] at hr
  exact (hP p B hp hn hs).not_gt hr

end SparseTriangle
