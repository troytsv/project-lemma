module

public import Lemma039.LatinRule

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {S : Finset ℝ}

theorem Rule.add (q : Rule S) (f g : ℝ → ℝ) :
    q.val (fun t => f t + g t) = q.val f + q.val g := q.val.map_add f g
theorem Rule.sub (q : Rule S) (f g : ℝ → ℝ) :
    q.val (fun t => f t - g t) = q.val f - q.val g := q.val.map_sub f g
theorem Rule.mul (q : Rule S) (a : ℝ) (f : ℝ → ℝ) :
    q.val (fun t => a * f t) = a * q.val f := q.val.map_smul a f
theorem Rule.congr (q : Rule S) {f g : ℝ → ℝ}
    (h : ∀ t, 0 < t → t < 1 → f t = g t) : q.val f = q.val g := by
  have e : |q.val (fun t => f t - g t)| ≤ 0 := q.norm _ 0 (by
    intro t ht hu
    rw [h t ht hu, sub_self, abs_zero])
  rw [q.sub] at e
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

def tri (x w t : ℝ) := max 0 (min (t-x) (x+2*w-t))
def cuts (x w : ℝ) : Finset ℝ := {x,x+w,x+2*w}
def reflected (x w t : ℝ) := tri x w t + tri (1-x-2*w) w t
def control (t : ℝ) := 16 * (tri 0 (1/4) t - tri (1/2) (1/4) t)
def basepoint (w : ℝ) (j : ℕ) := 2*w*(j:ℝ)

end LatinCalibration
end
