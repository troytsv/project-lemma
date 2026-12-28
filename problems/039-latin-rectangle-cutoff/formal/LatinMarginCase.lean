import LatinHull

open Finset LatinPhase
noncomputable section
namespace LatinCalibration.Checks

def marginDirection (a : Bool) : ℝ := if a then 1 else -1
def marginZero (_ : Bool × Bool) (_ : Bool) : ℝ := 0
def marginSkew (_ : Bool × Bool) (a : Bool) : ℝ := if a then 1/2 else -1/2

/-- At the closed margin the projected hull can contain zero while the
    signed probes fail the strict direction test. -/
theorem margin_closed :
    (Fintype.card Bool : ℝ) * 1 = 2 ∧
    (∀ a, marginDirection (id a) = marginDirection a) ∧
    (∑ a, marginDirection a) = 0 ∧ (∃ a, marginDirection a ≠ 0) ∧
    (∀ i a, |marginZero i a - probe id 2 i a| ≤ 1) ∧
    (¬ ∃ i, 0 < ∑ a, marginDirection a * marginZero i a) ∧
    (∃ μ : Law (Bool × Bool), ∀ a,
      ∑ i, μ.w i * (∑ c, projection id a c * marginZero i c) = 0) := by
  have eq : (Fintype.card Bool : ℝ) * 1 = 2 := by norm_num [Fintype.card_bool]
  have close : ∀ i a, |marginZero i a - probe id 2 i a| ≤ 1 := by
    rintro ⟨x, b⟩ a
    rw [abs_le]
    cases x <;> cases b <;> cases a <;>
      norm_num [marginZero, probe, projection, delta, Fintype.card_bool]
  refine ⟨eq, fun _ => rfl, ?_, ⟨true, ?_⟩, close, ?_, ?_⟩
  · norm_num [Fintype.sum_bool, marginDirection]
  · norm_num [marginDirection]
  · simp [marginZero]
  · obtain ⟨μ,_,r⟩ := zero_hull (τ := id) (fun _ => rfl) (by norm_num : (0 : ℝ) < 2)
      eq.le marginZero close
    exact ⟨μ,r⟩

/-- At half the required margin every observation may have the same
    nonzero centered projection, regardless of the common weights. -/
theorem margin_short :
    (1 : ℝ) < (Fintype.card Bool : ℝ) * 1 ∧
    (∀ i a, |marginSkew i a - probe id 1 i a| ≤ 1) ∧
    (¬ ∃ μ : Law (Bool × Bool), ∀ a,
      ∑ i, μ.w i * (∑ c, projection id a c * marginSkew i c) = 0) := by
  refine ⟨by norm_num [Fintype.card_bool], ?_, ?_⟩
  · rintro ⟨x, b⟩ a
    rw [abs_le]
    cases x <;> cases b <;> cases a <;>
      norm_num [marginSkew, probe, projection, delta, Fintype.card_bool]
  · rintro ⟨μ, hμ⟩
    have fixed (i : Bool × Bool) :
        (∑ c, projection id true c * marginSkew i c) = 1 / 2 := by
      norm_num [Fintype.sum_bool, projection, delta, marginSkew, Fintype.card_bool]
    have bad := hμ true
    simp only [fixed, ← sum_mul, μ.sum_one, one_mul] at bad
    norm_num at bad

end LatinCalibration.Checks
end
