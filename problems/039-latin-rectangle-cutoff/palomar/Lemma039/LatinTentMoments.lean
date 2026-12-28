module

public import Lemma039.LatinTents

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {S : Finset ℝ}

/-- Integrate the two quadratic pieces by differencing tails. The midpoint
    belongs to the right piece, and the final cut is outside both pieces. -/
private theorem tent_split (q : Rule S) {x w : ℝ}
    (hw : 0 < w) (hx : 0 ≤ x) (h1 : x + 2*w ≤ 1) (hc : cuts x w ⊆ S)
    (H : ℝ → ℝ → ℝ) (a b c d e f : ℝ)
    (hz : ∀ t, H t 0 = 0)
    (hl : ∀ t, H t (t-x) = poly a b c t)
    (hr : ∀ t, H t (x+2*w-t) = poly d e f t) :
    q.val (fun t => H t (tri x w t)) =
      (prim a b c (x+w) - prim a b c x) +
      (prim d e f (x+2*w) - prim d e f (x+w)) := by
  have hA : x ∈ S := hc (by simp [cuts])
  have hB : x+w ∈ S := hc (by simp [cuts])
  have hC : x+2*w ∈ S := hc (by simp [cuts])
  have hfun : (fun t => H t (tri x w t)) =
      (tail x (poly a b c) - tail (x+w) (poly a b c)) +
      (tail (x+w) (poly d e f) - tail (x+2*w) (poly d e f)) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, tail, tri]
    by_cases hm : x+w ≤ t
    · have ha : x ≤ t := by linarith
      have hmin : x+2*w-t ≤ t-x := by linarith
      by_cases hb : x+2*w ≤ t
      · have ht : x+2*w-t ≤ 0 := by linarith
        simp only [ite_eq_left ha, ite_eq_left hm, ite_eq_left hb, min_eq_right hmin,
          max_eq_left ht, hz, sub_self, add_zero]
      · have ht : 0 ≤ x+2*w-t := by linarith
        simp only [ite_eq_left ha, ite_eq_left hm, ite_eq_right hb, min_eq_right hmin,
          max_eq_right ht, hr, sub_self, sub_zero, zero_add]
    · have hb : ¬ x+2*w ≤ t := by linarith
      have hmin : t-x ≤ x+2*w-t := by linarith
      by_cases ha : x ≤ t
      · have ht : 0 ≤ t-x := by linarith
        simp only [ite_eq_left ha, ite_eq_right hm, ite_eq_right hb, min_eq_left hmin,
          max_eq_right ht, hl, sub_zero, add_zero]
      · have ht : t-x ≤ 0 := by linarith
        simp only [ite_eq_right ha, ite_eq_right hm, ite_eq_right hb, min_eq_left hmin,
          max_eq_left ht, hz, sub_zero, add_zero]
  have hB0 : 0 ≤ x+w := by linarith
  have hB1 : x+w ≤ 1 := by linarith
  rw [hfun, q.val.map_add, q.val.map_sub, q.val.map_sub,
    q.moment x hA hx (by linarith) a b c,
    q.moment (x+w) hB hB0 hB1 a b c,
    q.moment (x+w) hB hB0 hB1 d e f,
    q.moment (x+2*w) hC (by linarith) h1 d e f]
  ring

theorem Rule.tri_moment (q : Rule S) {x w : ℝ}
    (hw : 0 < w) (hx : 0 ≤ x) (h1 : x + 2*w ≤ 1) (hc : cuts x w ⊆ S) :
    q.val (fun t => (1-2*t)*tri x w t) = w^2*(1-2*(x+w)) := by
  rw [tent_split q hw hx h1 hc (fun t u => (1-2*t)*u)
    (-x) (1+2*x) (-2) (x+2*w) (-1-2*(x+2*w)) 2
    (by intro t; ring) (by intro t; unfold poly; ring) (by intro t; unfold poly; ring)]
  unfold prim
  ring

theorem Rule.tri_sq (q : Rule S) {x w : ℝ}
    (hw : 0 < w) (hx : 0 ≤ x) (h1 : x + 2*w ≤ 1) (hc : cuts x w ⊆ S) :
    q.val (fun t => tri x w t ^ 2) = 2*w^3/3 := by
  rw [tent_split q hw hx h1 hc (fun _ u => u^2)
    (x^2) (-2*x) 1 ((x+2*w)^2) (-2*(x+2*w)) 1
    (by intro t; ring) (by intro t; unfold poly; ring) (by intro t; unfold poly; ring)]
  unfold prim
  ring

end LatinCalibration
end
