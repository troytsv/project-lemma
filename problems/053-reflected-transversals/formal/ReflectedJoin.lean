import RoundReflect
import ReflectedPack
import ReflectedRates

/-! The reflected weights and the packing give a bound on the actual cover number. -/
namespace Reflected
open Finset CriticalJoin CriticalJoin.Restrict CriticalJoin.Lines
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v

private theorem count {d m n N p j : ℕ} (hd : 4 ≤ d)
    (base : (d + 1) * m ≤ (d - 1) * n + N)
    (many : N ≤ m + 2 * p) (packed : 2 * p + d * j ≤ (d * d + 2) * j) :
    d * m ≤ (d - 1) * n + (d * d + 1) * j := by
  rw [Nat.add_mul, Nat.one_mul] at base
  rw [Nat.add_mul] at packed
  rw [Nat.add_mul, Nat.one_mul]
  have enough := Nat.mul_le_mul_right j (show 1 ≤ d by omega)
  rw [Nat.one_mul] at enough
  omega

private theorem pay {d m n j : ℕ} (hd : 4 ≤ d)
    (bound : d * m ≤ (d - 1) * n + (d * d + 1) * j) (r : ℝ)
    (cost : ((d : ℝ) + 1) * r +
        (2 * a d + ((d : ℝ) + 1) * b d * d - ((d : ℝ) + 1)) * j ≤
        a d * n + ((d : ℝ) + 1) * b d * m) :
    ((d : ℝ) + 1) * r ≤ vertex d * n + edge d * m := by
  have bnd := Nat.cast_le (α := ℝ) |>.mpr bound
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega),
    Nat.cast_one] at bnd
  have lower := mul_le_mul_of_nonneg_left bnd (gain_pos hd).le
  have upper := mul_le_mul_of_nonneg_right (pays hd) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  unfold vertex edge
  linarith only [lower, upper, cost]

variable {X : Type u} {D : Type v} [DecidableEq X] [DecidableEq D]
    (A : Finset D) (G : D → Finset X) (U : Finset X)

/-- The capped case uses only the exact incidence hypothesis and the
number of targets each ID covers inside U. -/
theorem capped {d : ℕ} (hd : 4 ≤ d)
    (rows : ∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d+1)
    (cap : ∀ i ∈ A, (G i ∩ U).card ≤ d) :
    ((d : ℝ) + 1) * (rank A G U : ℝ) ≤ vertex d * A.card + edge d * U.card := by
  obtain ⟨x, nn, unit, total, many⟩ :=
    RoundReflect.weigh A G U (d := d) (by omega) (by omega) rows
  let H := A.filter fun i => (G i ∩ U).card = d ∧ x i = 2 / ((d + 1 : ℕ) : ℝ)
  have ph : 0 < (d : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have both (i : D) (hi : i ∈ H) :
      (G i ∩ U).card = d ∧ ((d : ℝ) + 1) * x i = 2 := by
    obtain ⟨_, eq, val⟩ := mem_filter.mp hi
    exact ⟨eq, by rw [val, Nat.cast_succ, mul_div_cancel₀ _ ph.ne']⟩
  obtain ⟨T, _, _, packed, cost⟩ :=
    residual hd nn unit (by rw [total, Nat.cast_succ, mul_div_cancel₀ _ ph.ne'])
      (show H ⊆ A from filter_subset _ _) both
  exact pay hd (count hd (incidence hd rows cap) many packed) _ cost

/-- A large column pays for itself. Erasing it does not affect any surviving row. -/
theorem indexed {d : ℕ} (hd : 4 ≤ d)
    (rows : ∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d+1) :
    ∃ S ⊆ A, (∀ p ∈ U, ∃ i ∈ S, p ∈ G i) ∧
      ((d : ℝ)+1) * S.card ≤ vertex d * A.card + edge d * U.card := by
  induction A using Finset.strongInductionOn generalizing U with
  | _ A ih =>
    by_cases cap : ∀ i ∈ A, (G i ∩ U).card ≤ d
    · have covered (p : X) (hp : p ∈ U) : ∃ i ∈ A, p ∈ G i := by
        have h : 0 < (A.filter fun i => p ∈ G i).card := by rw [rows p hp]; omega
        obtain ⟨i, hi⟩ := card_pos.mp h
        exact ⟨i, mem_filter.mp hi⟩
      obtain ⟨S, sub, size, hit⟩ := choose_ids covered
      refine ⟨S, Subset.trans sub (filter_subset _ _), hit, ?_⟩
      rw [size]
      exact capped A G U hd rows cap
    · obtain ⟨i, hi, big⟩ : ∃ i ∈ A, d < (G i ∩ U).card := by
        by_contra! hf
        exact cap hf
      have rest (p : X) (hp : p ∈ U \ G i) :
          ((A.erase i).filter fun j => p ∈ G j).card = d+1 := by
        obtain ⟨hu, miss⟩ := mem_sdiff.mp hp
        have eq : (A.erase i).filter (fun j => p ∈ G j) = A.filter (fun j => p ∈ G j) := by
          ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun t => ⟨t.1.2,t.2⟩, fun t =>
            ⟨⟨fun e => miss (e ▸ t.2), t.1⟩, t.2⟩⟩
        rw [eq, rows p hu]
      obtain ⟨T, sub, ht, cost⟩ := ih (A.erase i) (erase_ssubset hi) _ rest
      have outside : i ∉ T := fun hi' => (mem_erase.mp (sub hi')).1 rfl
      refine ⟨insert i T, insert_subset hi (Subset.trans sub (erase_subset _ _)), ?_, ?_⟩
      · intro p hp
        by_cases covered : p ∈ G i
        · exact ⟨i, mem_insert_self _ _, covered⟩
        obtain ⟨j, hj, hjp⟩ := ht p (mem_sdiff.mpr ⟨hp,covered⟩)
        exact ⟨j, mem_insert_of_mem hj, hjp⟩
      · have ai : (A.erase i).card + 1 = A.card := card_erase_add_one hi
        have ui : (U \ G i).card + (d+1) ≤ U.card := by
          have size := card_sdiff_add_card_inter U (G i)
          rw [inter_comm] at size
          omega
        have ce : ((A.erase i).card : ℝ) + 1 = A.card := by exact_mod_cast ai
        have cu : ((U \ G i).card : ℝ) + ((d : ℝ)+1) ≤ U.card := by exact_mod_cast ui
        have removed := mul_le_mul_of_nonneg_left cu (edge_pos hd).le
        rw [card_insert_of_notMem outside, Nat.cast_add, Nat.cast_one, ← ce]
        linarith only [cost, removed, normalized d]

end Reflected
