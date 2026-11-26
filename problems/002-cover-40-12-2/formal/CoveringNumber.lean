import L14.Covering

/-! The usual pair covering number, with a bridge to indexed capacity-bounded covers. -/

namespace CoverForty

open Finset

/-- Feasibility permits arbitrarily labeled block slots and repeated blocks. -/
def Feasible (v k b : ℕ) : Prop :=
  ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧ L14.CoversPairs B

/-- The smallest feasible number of exactly-sized blocks. The natural-number infimum
is zero for an empty feasible set, and all exact-value results below have witnesses. -/
noncomputable def coveringNumber (v k : ℕ) : ℕ :=
  sInf (L14.coveringBlockCounts v k)

theorem feasible_iff_exact {v k b : ℕ} (hk : k ≤ v) :
    Feasible v k b ↔ b ∈ L14.coveringBlockCounts v k := by
  constructor
  · rintro ⟨B, hsize, hcover⟩
    have extent (i : Fin b) :=
      (B i).exists_superset_card_eq (hsize i) (by simpa using hk)
    choose D hsub hcard using extent
    refine ⟨D, hcard, ?_⟩
    intro x y hxy
    obtain ⟨i, hx, hy⟩ := hcover x y hxy
    exact ⟨i, hsub i hx, hsub i hy⟩
  · rintro ⟨B, hsize, hcover⟩
    exact ⟨B, fun i => (hsize i).le, hcover⟩

/-- Labels on the points and block slots can be replaced by finite cardinalities. -/
theorem feasible_of_fintypes {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P]
    {v k b : ℕ} (hp : Fintype.card P = v) (hi : Fintype.card I = b)
    (B : I → Finset P) (hsize : ∀ i, (B i).card ≤ k) (hcover : L14.CoversPairs B) :
    Feasible v k b := by
  classical
  let ep := Fintype.equivFinOfCardEq hp
  let ei := Fintype.equivFinOfCardEq hi
  refine ⟨fun i => (B (ei.symm i)).map ep.toEmbedding, ?_, ?_⟩
  · intro i
    simpa using hsize (ei.symm i)
  · intro x y hxy
    obtain ⟨i, hx, hy⟩ := hcover (ep.symm x) (ep.symm y) (ep.symm.injective.ne hxy)
    exact ⟨ei i,
      mem_map.mpr ⟨_, by simpa using hx, ep.apply_symm_apply x⟩,
      mem_map.mpr ⟨_, by simpa using hy, ep.apply_symm_apply y⟩⟩

theorem coveringNumber_le {v k b : ℕ} (hk : k ≤ v) (h : Feasible v k b) :
    coveringNumber v k ≤ b :=
  Nat.sInf_le ((feasible_iff_exact hk).mp h)

/-- An indexed witness and a lower bound establish the conventional optimum.
Taking the image of the indexed family removes repeated blocks. Its distinct-block
count can only fall, so the lower bound forces that image to have the optimum size. -/
theorem coveringNumber_eq_of_bounds {v k b : ℕ} (hk : k ≤ v)
    (hupper : Feasible v k b) (hlower : ∀ c, Feasible v k c → b ≤ c) :
    coveringNumber v k = b := by
  have h := Nat.sInf_mem ⟨b, (feasible_iff_exact hk).mp hupper⟩
  exact le_antisymm (coveringNumber_le hk hupper) (hlower _ ((feasible_iff_exact hk).mpr h))

/-- The least indexed count is also the least count of distinct blocks. -/
theorem coveringNumber_isLeast_distinct {v k b : ℕ}
    (h : b ∈ L14.coveringBlockCounts v k) :
    IsLeast {m : ℕ | ∃ D : Finset (Finset (Fin v)), D.card = m ∧
      (∀ A ∈ D, A.card = k) ∧ ∀ x y, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A}
      (coveringNumber v k) := by
  classical
  have lower (D : Finset (Finset (Fin v))) (hsize : ∀ A ∈ D, A.card = k)
      (hcover : ∀ x y, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A) :
      coveringNumber v k ≤ D.card := by
    apply Nat.sInf_le (s := L14.coveringBlockCounts v k)
    refine ⟨fun i => D.equivFin.symm i, fun i => hsize _ (D.equivFin.symm i).property, ?_⟩
    intro x y hxy
    obtain ⟨A, hA, hx, hy⟩ := hcover x y hxy
    exact ⟨D.equivFin ⟨A, hA⟩, by simpa using hx, by simpa using hy⟩
  obtain ⟨B, hsize, hcover⟩ := Nat.sInf_mem ⟨b, h⟩
  let D := univ.image B
  have hsize' : ∀ A ∈ D, A.card = k := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact hsize i
  have hcover' : ∀ x y, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A := by
    intro x y hxy
    obtain ⟨i, hx, hy⟩ := hcover x y hxy
    exact ⟨B i, mem_image_of_mem B (mem_univ i), hx, hy⟩
  have hcard : D.card ≤ coveringNumber v k := by
    simpa [D, coveringNumber] using (card_image_le (s := univ) (f := B))
  refine ⟨⟨D, le_antisymm hcard (lower D hsize' hcover'), hsize', hcover'⟩, ?_⟩
  rintro m ⟨D', rfl, hs, hc⟩
  exact lower D' hs hc

end CoverForty
