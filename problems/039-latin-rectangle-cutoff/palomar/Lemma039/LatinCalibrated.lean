module

public import Lemma039.LatinEstimate

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p : ℕ} [Fact p.Prime] {N : ℝ}

theorem fixed_pair (p : ℕ) [Fact p.Prime] (f : Signal τ) (n : 0 ≤ N) (i : E × Bool)
    (h : Balanced (profile p f N i) (choice p f N i)) (z : E → H m) (b : H m) (a c : E) :
    |squareMean (p := p) (midDist z (choice p f N i) a c b) -
      (1/3 - 2*projection τ a c / (3*width p)) -
      cost p z (choice p f N i) b a - cost p z (choice p f N i) b c| ≤
      pairPrice f.K N * eps p / width p := by
  let g := choice p f N i
  obtain ⟨S,q,hc,h0,ha⟩ := exists_rule_for f.knots p z g b
  let Q := q.val (fun t => dev p z g b a t * dev p z g b c t)
  have sq : |Q - eps p^2 * (projection τ a c / 3)| ≤ crossPrice f.K N * eps p / width p := by
    rw [← f.gram q hc a c,← q.mul]
    unfold Q
    rw [← q.sub]
    exact q.norm _ _ (fun t lo hi => square_approx p f n i h z b a c t lo.le hi.le)
  have cmp : |Q - projection τ a c / (3*width p)| ≤
      crossPrice f.K N * eps p / width p + (2/3)*eps p / width p :=
    (abs_sub_le _ _ _).trans (add_le_add sq (eps_projection p τ a c))
  have e : squareMean (p := p) (midDist z g a c b) -
      (1/3 - 2*projection τ a c / (3*width p)) -
      cost p z g b a - cost p z g b c =
      -(2 * (Q - projection τ a c / (3*width p))) := by
    unfold Q
    rw [mul_sub 2,second_cost q h0 z g b a c (ha a) (ha c)]
    ring
  change |squareMean (p := p) (midDist z g a c b) - _ - _ - _| ≤ _
  rw [e,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by unfold pairPrice; ring)

theorem averaged_pair [NeZero m] (p : ℕ) [Fact p.Prime] (f : Signal τ) (n : 0 ≤ N)
    (i : E × Bool) (h : Balanced (profile p f N i) (choice p f N i))
    (z : E → H m) (a c : E) :
    |calibrationError (p := p) τ a c (midDist z (choice p f N i) a c) -
      err p z (choice p f N i) a - err p z (choice p f N i) c| ≤
      pairPrice f.K N * eps p / width p := by
  have e := rowMean_abs (m := m) fun b _ => fixed_pair p f n i h z b a c
  rw [rowMean_sub,rowMean_sub,rowMean_sub,rowMean_const] at e
  exact e

end LatinCalibration
end
