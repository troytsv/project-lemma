module

public import Lemma039.LatinRule

@[expose] public section

noncomputable section
namespace LatinCalibration

/-- The same distribution function gives the same key, independently of
    any witnesses for its slope bounds. -/
def quant (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ F x ≤ u}

theorem quant_pair (F : ℝ → ℝ) (left : F 0 = 0) (right : F 1 = 1)
    (slopes : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (v-u)/2 ≤ F v-F u ∧ F v-F u ≤ 2*(v-u)) : Quantile F (quant F) := by
  refine ⟨left, right, slopes, ?_⟩
  intro u u0 u1
  let s : Set ℝ := {z : ℝ | 0 ≤ z ∧ z ≤ 1 ∧ F z ≤ u}
  let x := sSup s
  have zmem : (0 : ℝ) ∈ s := ⟨le_rfl, zero_le_one, left.le.trans u0⟩
  have ne : s.Nonempty := ⟨0, zmem⟩
  have bd : BddAbove s := ⟨1, fun _ hz => hz.2.1⟩
  have x0 : 0 ≤ x := le_csSup bd zmem
  have x1 : x ≤ 1 := csSup_le ne fun _ hz => hz.2.1
  refine ⟨x0, x1, ?_⟩
  change F x = u
  -- Moving halfway by the residual gives both an upper bound and a member.
  have lo : x ≤ x + (u - F x) / 2 := by
    apply csSup_le ne
    intro z hz
    have zx : z ≤ x := le_csSup bd hz
    linarith only [hz.2.2, (slopes z x hz.1 zx x1).2]
  have hi : x + (u - F x) / 2 ≤ 1 := by
    linarith only [u1, right, (slopes x 1 x0 x1 le_rfl).2]
  have mem : x + (u - F x) / 2 ∈ s := by
    refine ⟨x0.trans lo, hi, ?_⟩
    linarith only [(slopes x _ x0 lo hi).2]
  have rev : x + (u - F x) / 2 ≤ x := le_csSup bd mem
  linarith only [lo, rev]

theorem Quantile.le_iff {F g : ℝ → ℝ} (q : Quantile F g) {u t : ℝ}
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    g u ≤ t ↔ u ≤ F t := by
  obtain ⟨g0, g1, fg⟩ := q.inv u u0 u1
  constructor
  · intro h
    linarith only [h, fg, (q.slopes _ _ g0 h t1).1]
  · intro h
    apply le_of_not_gt
    intro ht
    linarith only [h, ht, fg, (q.slopes _ _ t0 ht.le g1).1]

theorem Quantile.lt_iff {F g : ℝ → ℝ} (q : Quantile F g) {u t : ℝ}
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    g u < t ↔ u < F t := by
  obtain ⟨g0, g1, fg⟩ := q.inv u u0 u1
  constructor
  · intro h
    linarith only [h, fg, (q.slopes _ _ g0 h.le t1).1]
  · intro h
    apply lt_of_not_ge
    intro ht
    linarith only [h, ht, fg, (q.slopes _ _ t0 ht g1).1]

end LatinCalibration
end
