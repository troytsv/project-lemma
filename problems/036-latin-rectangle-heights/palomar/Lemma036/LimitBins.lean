module

public import Lemma036.Painting

@[expose] public section

open Finset
namespace LatinLimit

/-- Merge the tail into the last full bin. Even if a symbol has the same
position in all rows, each bin has room for all its occurrences. -/
theorem repair_layout {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) (P : LatinGrid.Layout k n) :
    ∃ R : LatinRectangle.Rectangle k n, ∀ i x,
      |((R.pos i x).val : ℚ) - (P i x).val| ≤ 2 * (k : ℚ) := by
  have hp : 0 < k := by omega
  have hb : 0 < n / k := Nat.div_pos hkn.le hp
  let bin : Fin n → Fin (n / k) := fun p => ⟨min (p.val / k) (n / k - 1), by omega⟩
  have room (d : Fin (n / k)) : k ≤ (univ.filter (fun p => bin p = d)).card := by
    have hr : (d.val + 1) * k ≤ n := (Nat.le_div_iff_mul_le hp).mp d.isLt
    calc
      k = (LatinGrid.sectionAt n (d.val * k) ((d.val + 1) * k)).card := by
        rw [LatinGrid.section_card hr, Nat.succ_mul, Nat.add_sub_cancel_left]
      _ ≤ _ := by
        apply card_le_card
        intro p h
        have h₁ : d.val ≤ p.val / k := (Nat.le_div_iff_mul_le hp).mpr (mem_filter.mp h).2.1
        have h₂ : p.val / k < d.val + 1 := (Nat.div_lt_iff_lt_mul hp).mpr (mem_filter.mp h).2.2
        refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
        change min (p.val / k) (n / k - 1) = d.val
        omega
  have rows (i : Fin k) (d : Fin (n / k)) :
      (univ.filter (fun x => bin (P i x) = d)).card = (univ.filter (fun p => bin p = d)).card := by
    simpa only [sum_boole, Nat.cast_id] using
      Equiv.sum_comp (P i) (fun p => if bin p = d then (1 : ℕ) else 0)
  have cap (d : Fin (n / k)) (x : Fin n) :
      (univ.filter (fun i => bin (P i x) = d)).card ≤ (univ.filter (fun p => bin p = d)).card := by
    calc
      _ ≤ (univ : Finset (Fin k)).card := card_filter_le _ _
      _ = k := by rw [card_univ, Fintype.card_fin]
      _ ≤ _ := room d
  obtain ⟨R, hR⟩ := LatinGrid.realize_bins hkn bin (fun i x => bin (P i x)) rows cap
  have near (p q : Fin n) (h : bin p = bin q) : (p.val : ℚ) ≤ q.val + 2 * (k : ℚ) := by
    have h₁ : p.val / k ≤ n / k :=
      (Nat.le_div_iff_mul_le hp).mpr ((Nat.div_mul_le_self p.val k).trans p.isLt.le)
    have h₂ : p.val / k < (bin p).val + 2 := by
      change p.val / k < min (p.val / k) (n / k - 1) + 2
      omega
    have h₃ := (Nat.div_lt_iff_lt_mul hp).mp h₂
    rw [h, Nat.add_mul] at h₃
    have h₄ : (bin q).val * k ≤ q.val :=
      (Nat.mul_le_mul_right k (min_le_left (q.val / k) (n / k - 1))).trans
        (Nat.div_mul_le_self q.val k)
    exact_mod_cast (show p.val ≤ q.val + 2 * k by omega)
  refine ⟨R, fun i x => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [near _ _ (hR i x).symm]
  · linarith only [near _ _ (hR i x)]

end LatinLimit
