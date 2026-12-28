module

public import Lemma039.LatinRepairLoad

@[expose] public section

open Finset LatinGrid
namespace LatinRepair
variable {k n w t : ℕ}

/-- Every destination in the requested bin moves the entry less than two widths.
In the merged last bin both flaps are zero. -/
theorem local_move (g : Strip n w) (u : Coin w) (p r : Fin n)
    (h : g.base r = g.land u p) : |(r.val:ℚ)-p.val| < 2*w := by
  let d := g.land u p
  have hr : g.lo d ≤ r.val ∧ r.val < g.hi d := (g.base_iff r d).mp h
  have hp : g.Admits u p d := g.lands u p
  unfold Strip.Admits at hp
  have both : p.val < r.val+2*w ∧ r.val < p.val+2*w := by
    by_cases hd : d.val < g.last
    · have e : g.hi d = g.lo d+w := ite_eq_left hd
      have ha := g.flap_bound d.val u
      have hb := g.flap_bound (d.val+1) u
      omega
    · have ha : g.flap d.val u = 0 := ite_eq_right (by omega)
      have hb : g.flap (d.val+1) u = 0 := ite_eq_right (by omega)
      have hlen := g.bounds d
      omega
  have h₁ : (p.val:ℚ) < r.val+2*(w:ℚ) := by exact_mod_cast both.1
  have h₂ : (r.val:ℚ) < p.val+2*(w:ℚ) := by exact_mod_cast both.2
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Total error of the pairwise sums, with both orientations counted. -/
def drift (P Q : Layout k n) : ℚ :=
  ∑ x, ∑ y, |rowDist Q x y - rowDist P x y|

theorem raw_change (P Q : Layout k n) :
    2 * |raw Q - raw P| ≤ drift P Q := by
  have h : drift Q P = drift P Q :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm _ _
  have a : 2*raw Q ≤ 2*raw P + drift P Q := raw_growth P Q
  have b : 2*raw P ≤ 2*raw Q + drift Q P := raw_growth Q P
  rcases le_total (raw P) (raw Q) with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith

/-- Keep the intermediate distance estimate of LatinGrid.bill_growth so that
the same chosen rectangle controls both signs of the change in score. -/
theorem drift_bound (P Q : Layout k n) (hw : 0 < w)
    (h : ∀ i x, |((Q i x).val:ℚ) - (P i x).val| < 2*w) :
    drift P Q ≤ 2 * (136*(k:ℚ)*n*w^2 +
      bill P (fun i x => ((Q i x).val:ℚ) - (P i x).val)) := by
  let D (i : Fin k) (x : Fin n) := ((Q i x).val:ℚ) - (P i x).val
  let F (x y : Fin n) := |∑ i, (if P i x < P i y then (-1:ℚ) else 1) * D i x|
  let G (x y : Fin n) := ∑ i, 16*(w:ℚ)*near (4*w) (P i x) (P i y)
  have hh (i : Fin k) (x : Fin n) : |((Q i x).val:ℚ) - (P i x).val| ≤ 4*w := by
    linarith only [h i x, Nat.cast_nonneg (α:=ℚ) w]
  have pair (x y : Fin n) :
      |rowDist Q x y - rowDist P x y| ≤ G x y + (F x y + F y x) := by
    let f (x y : Fin n) := ∑ i, (if P i x < P i y then (-1:ℚ) else 1) * D i x
    have tri := abs_triangle (rowDist Q x y - rowDist P x y) (f x y + f y x) 0
    simp only [sub_zero] at tri
    refine tri.trans (add_le_add ?_ (abs_add_le _ _))
    unfold f D rowDist
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun i _ =>
      bill_row w (P i x) (P i y) (Q i x) (Q i y) (hh i x) (hh i y)
  have hp := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => pair x y
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f := fun x y => F y x)] at hp
  have hg : (∑ x, ∑ y, G x y) ≤ 272*(k:ℚ)*n*w^2 := bill_near P w hw
  change drift P Q ≤ _ at hp
  change drift P Q ≤ 2 * (136*(k:ℚ)*n*w^2 + ∑ x, ∑ y, F x y)
  linarith only [hp,hg]

def cost (k n t w : ℕ) : ℚ :=
  160*(k:ℚ)*n*w^2 + 6*(n:ℚ)^2*t*w

/-- The same physical Latin rectangle satisfies all three conclusions. -/
def Good (P : Layout k n) (R : LatinRectangle.Rectangle k n) (t w : ℕ) : Prop :=
  (∀ i x, |((R.pos i x).val:ℚ)-(P i x).val| < 2*w) ∧
  drift P R.pos ≤ 2 * cost k n t w ∧
  |LatinRectangle.imbalance R - raw P| ≤ cost k n t w

/-- Separate capacity from variance. This applies to any strip with a risk bound. -/
theorem paint (g : Strip n w) (P : Layout k n) (hkn : k < n)
    (ht : 0 < t) (hk : k ≤ t^2) (hrisk : odds (g.overflow P) ≤ 1/4) :
    ∃ R : LatinRectangle.Rectangle k n, Good P R t w := by
  have hw := g.pos
  have hn : 0 < n := by omega
  have : NeZero (2*w) := ⟨ne_of_gt (Nat.mul_pos (by decide) hw)⟩
  obtain ⟨ω,hω,hshift⟩ := choose_light (fun ω => bill P (g.shifts P ω))
    (fun _ => bill_nonneg _ _) (by positivity :
      0 < 2*(n:ℚ)^2*t*w + 12*k*n*(w:ℚ)^2)
    (g.summed_shift P ht hk) hrisk
  obtain ⟨R,hR⟩ := g.paint hkn P ω hω
  obtain ⟨σ,hσ⟩ := ave_has (fun σ => bill P (g.offset R σ))
  let Q := (g.recolor R σ).pos
  have move (i : Fin k) (x : Fin n) :
      |((Q i x).val:ℚ)-(P i x).val| < 2*w :=
    local_move g (ω i) (P i x) (Q i x) ((g.stays R σ i x).trans (hR i x))
  have split : (fun i x => ((Q i x).val:ℚ)-(P i x).val) =
      fun i x => g.shifts P ω i x + g.offset R σ i x := by
    funext i x
    simp only [Strip.offset, hR, Strip.shifts, Strip.shift, Q]
    ring
  have hb := drift_bound P Q hw move
  rw [split] at hb
  have dist : drift P Q ≤ 2*cost k n t w := by
    unfold cost
    linarith only [hb, bill_add P (g.shifts P ω) (g.offset R σ),
      hshift,hσ,g.summed_offset R P ht hk]
  refine ⟨g.recolor R σ,move,dist,?_⟩
  change |raw Q - raw P| ≤ cost k n t w
  linarith only [raw_change P Q,dist]

end LatinRepair
