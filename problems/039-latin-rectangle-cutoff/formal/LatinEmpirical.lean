import LatinIntegral
import LatinProduct

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] {m p : ℕ} [Fact p.Prime]

private theorem sCmp (f g : ZMod p → ℝ) (h : ∀ s, f s ≤ g s) : sMean f ≤ sMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) (wide p).le

theorem cdf_interval (p : ℕ) [Fact p.Prime] (z : E → H m)
    (g : E → ℝ → ℝ) (b : H m) (a : E) {u v : ℝ} (uv : u ≤ v) :
    0 ≤ cdf p z g b a u ∧ cdf p z g b a u ≤ cdf p z g b a v ∧ cdf p z g b a v ≤ 1 := by
  refine ⟨?_,?_,?_⟩
  · exact (sMean_const p 0).symm.le.trans <| sCmp _ _ fun _ => (hit_bounds _ _).1
  · apply sCmp
    intro s
    unfold hit
    split_ifs with lo hi
    · rfl
    · exact (hi (lo.trans uv)).elim
    · exact zero_le_one
    · rfl
  · exact le_trans (sCmp _ _ fun _ => (hit_bounds _ _).2) (sMean_const p 1).le

private def pair (x y : ℝ) := x+y-2*x*y

private theorem pair_change {x y X Y : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) :
    |pair x y - pair X Y| ≤ (X-x)+(Y-y) := by
  rw [show pair x y - pair X Y = (1-2*y)*(x-X) + (1-2*X)*(y-Y) by unfold pair; ring]
  have one {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) : |1-2*w| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [w1], by linarith only [w0]⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy),
    neg_sub,neg_sub]
  exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr hx) (one hy0 hy1))
    (mul_le_of_le_one_left (sub_nonneg.mpr hy) (one hX0 hX1))

variable [Nonempty E]

/-- The real integral defining the linear shift, including CDF jumps and all ties. -/
theorem cost_integral (p : ℕ) [Fact p.Prime] (z : E → H m)
    (g : E → ℝ → ℝ) (b : H m) (a : E) :
    Riemann (fun t => (1-2*t)*(cdf p z g b a t-t)) (cost p z g b a) := by
  let C := cdf p z g b a
  obtain ⟨S,_,_,s0,ha⟩ := exists_rule_for ∅ p z g b
  refine riemann_jumps (M := fun t => C t+3*t) ?_ S
    (fun q hs => first_cost q (hs s0) z g b a fun s => hs (ha a s))
  intro u v u0 uv v1
  obtain ⟨cu,cc,cv⟩ := cdf_interval p z g b a uv
  have e (t : ℝ) : (1-2*t)*(cdf p z g b a t-t) = pair (C t) t - pair t t := by
    unfold C pair
    ring
  have a1 := pair_change cc uv u0 (uv.trans v1) (cu.trans cc) cv
  have a2 := pair_change uv uv u0 (uv.trans v1) (u0.trans uv) v1
  rw [e u,e v,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
  unfold C
  exact le_of_eq (by ring)

/-- Conditional product average at a fixed transformation. Only s,t are
    independent. The two copies use exactly the same empirical pool. -/
theorem distance_integral (p : ℕ) [Fact p.Prime] (z : E → H m)
    (g : E → ℝ → ℝ) (b : H m) (a c : E) :
    Riemann (fun t => cdf p z g b a t + cdf p z g b c t -
      2 * cdf p z g b a t * cdf p z g b c t)
      (squareMean (p := p) (midDist z g a c b)) := by
  let C := cdf p z g b a
  let D := cdf p z g b c
  obtain ⟨S,_,_,s0,ha⟩ := exists_rule_for ∅ p z g b
  refine riemann_jumps (M := fun t => C t+D t) ?_ S ?_
  · intro u v _ uv _
    obtain ⟨ca,cc,cv⟩ := cdf_interval p z g b a uv
    obtain ⟨da,dd,dv⟩ := cdf_interval p z g b c uv
    refine (pair_change cc dd da (dd.trans dv) (ca.trans cc) cv).trans ?_
    unfold C D
    exact le_of_eq (by ring)
  intro W q hs
  have first (d : E) := first_cost q (hs s0) z g b d (fun s => hs (ha d s))
  have second := second_cost q (hs s0) z g b a c (fun s => hs (ha a s)) (fun s => hs (ha c s))
  have e : (fun t => cdf p z g b a t + cdf p z g b c t - 2*cdf p z g b a t*cdf p z g b c t) =
      fun t => poly 0 2 (-2) t + (1-2*t)*dev p z g b a t + (1-2*t)*dev p z g b c t
               - 2*(dev p z g b a t * dev p z g b c t) := by
    funext t
    unfold dev poly
    ring
  rw [e,q.sub,q.add,q.add,q.baseline (hs s0),first,first,q.mul,second]
  ring

end LatinCalibration
end
