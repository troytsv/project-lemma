module

public import Lemma039.LatinSCTent
public import Lemma039.LatinUniform

@[expose] public section

open Finset LatinCalibration LatinPhase
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E]

def anchors (τ : E → E) (a c : E) : Finset ℝ :=
  (sites (root E) a ∪ sites (root E) (τ a)) ∪
    (sites (root E) c ∪ sites (root E) (τ c))

theorem anchors_card (τ : E → E) (a c : E) : (anchors τ a c).card ≤ 8 := by
  have pair (i : E) : (sites (root E) i ∪ sites (root E) (τ i)).card ≤ 4 :=
    (card_union_le _ _).trans
      (Nat.add_le_add (sites_two (root E) i) (sites_two (root E) (τ i)))
  unfold anchors
  exact (card_union_le _ _).trans (Nat.add_le_add (pair a) (pair c))

variable [DecidableEq E] {τ : E → E}

private theorem wave_formula (ht : Function.Involutive τ) (a : E) (t : ℝ) :
    waveSum τ (root E) a t =
      (basis (root E) a t + basis (root E) (τ a) t) / 2 -
        (∑ i : E, basis (root E) i t) / (Fintype.card E : ℝ) :=
  projection_apply ht (fun i => basis (root E) i t) a

variable [Nonempty E]

theorem wave_bound (ht : Function.Involutive τ) (a : E) (t : ℝ) :
    |waveSum τ (root E) a t| ≤ root E := by
  have hb (i : E) := basis_bounds (root_pos E) (root_fits E) i t
  have lo : 0 ≤ (∑ i : E, basis (root E) i t) / (Fintype.card E : ℝ) :=
    div_nonneg (sum_nonneg fun i _ => (hb i).1) (card_real_pos E).le
  have hi : (∑ i : E, basis (root E) i t) / (Fintype.card E : ℝ) ≤ root E := by
    rw [div_le_iff₀ (card_real_pos E)]
    calc
      _ ≤ ∑ _i : E, root E := sum_le_sum fun i _ => (hb i).2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  rw [wave_formula ht, abs_le]
  exact ⟨by linarith only [(hb a).1, (hb (τ a)).1, hi],
    by linarith only [(hb a).2, (hb (τ a)).2, lo]⟩

/-- The common centering term cancels, so the difference needs only four
    reflected tents, even when some labels or sites coincide. -/
theorem wave_diff (ht : Function.Involutive τ) (a c : E) (t : ℝ) :
    |waveSum τ (root E) a t - waveSum τ (root E) c t| ≤ root E ∧
    (waveSum τ (root E) a t ≠ waveSum τ (root E) c t →
      ∃ x ∈ anchors τ a c, |t - x| ≤ radius (root E)) := by
  simp only [wave_formula ht]
  constructor
  · have hb (i : E) := basis_bounds (root_pos E) (root_fits E) i t
    rw [abs_le]
    exact ⟨by linarith only [(hb a).1, (hb (τ a)).1, (hb c).2, (hb (τ c)).2],
      by linarith only [(hb a).2, (hb (τ a)).2, (hb c).1, (hb (τ c)).1]⟩
  · intro hne
    by_contra hnone
    have off (i : E) (inc : sites (root E) i ⊆ anchors τ a c) :
        basis (root E) i t = 0 := by
      by_contra h
      obtain ⟨x, hx, e⟩ := basis_active (root_pos E) i t h
      exact hnone ⟨x, inc hx, e⟩
    apply hne
    rw [off a (fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl h)))),
      off (τ a) (fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inr h)))),
      off c (fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inl h)))),
      off (τ c) (fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inr h))))]

end LatinStrict
end
