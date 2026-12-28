module

public import Lemma039.LatinSCLocal
public import Lemma039.LatinRefOrder

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinStrict

/-- An inversion or arbitrary tie can only cost the difference of the two
    profiles evaluated at a single shared point. -/
theorem inversion {F G f g : ℝ → ℝ} {u v : ℝ} (a : Quantile F f) (c : Quantile G g)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (lt : u < v → g v ≤ f u) (gt : v < u → f u ≤ g v) :
    |u-v| ≤ |F (f u) - G (f u)| := by
  obtain ⟨u0,u1,fu⟩ := a.inv u hu.1 hu.2
  obtain ⟨v0,v1,gv⟩ := c.inv v hv.1 hv.2
  rw [fu]
  rcases lt_trichotomy u v with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    linarith only [(c.slopes _ _ v0 (lt h) u1).1,lt h,gv,neg_le_abs (u-G (f u))]
  · rw [h, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [abs_of_pos (sub_pos.mpr h)]
    linarith only [(c.slopes _ _ u0 (gt h) v1).1,gt h,gv,le_abs_self (u-G (f u))]

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E] {τ : E → E}
  {p : ℕ} [Fact p.Prime]

private theorem term (τ : E → E) (i : E × Bool) (a : E) (p : ℕ) [Fact p.Prime] {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    |(probe τ (marginN E) i a / width p) * control t| ≤ rho E p / 2 := by
  refine (scaled_displacement p (v := 1) (probe_bound τ (margin_pos E).le i a)
    (by rw [mul_one]; exact control_bound t lo hi)).trans_eq ?_
  unfold marginN rho
  ring

theorem nearby (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (i : E × Bool) (a c : E) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (lt : u < v → maps p τ i c v ≤ maps p τ i a u)
    (gt : v < u → maps p τ i a u ≤ maps p τ i c v) :
    |u-v| ≤ rho E p ∨ (|u-v| ≤ delta E p ∧ ∃ x ∈ anchors τ a c, |u-x| ≤ 1/root E^2) := by
  let t := maps p τ i a u
  let F := profile p (standard ht) (marginN E) i
  have ok : eps p * scale (standard ht).K (marginN E) ≤ 1/2 :=
    ready (K := lipK E) (N := marginN E) large
  have q : Balanced F (maps p τ i) := balance ht (standard ht) (margin_pos E).le ok i
  have bad : |u-v| ≤ |F a t-F c t| := inversion (q.quantile a) (q.quantile c) hu hv lt gt
  obtain ⟨lo,hi,inv⟩ := (q.quantile a).inv u hu.1 hu.2
  let R (b : E) := probe τ (marginN E) i b / width p * control t
  let G (b : E) := waveSum τ (root E) b t
  have fr (b : E) : F b t = t + eps p * G b + R b := rfl
  have hr (b : E) : |R b| ≤ rho E p/2 := term τ i b p lo hi
  have h₁ : |u-v| ≤ eps p * |G a-G c| + rho E p := by
    refine bad.trans ?_
    rw [fr, fr, show t + eps p * G a + R a - (t + eps p * G c + R c) =
      eps p * (G a-G c) + (R a - R c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (eps_pos p)]
    exact add_le_add le_rfl ((abs_sub _ _).trans (by linarith only [hr a,hr c]))
  by_cases h : G a = G c
  · left
    simpa only [h, sub_self, abs_zero, mul_zero, zero_add] using h₁
  right
  have bounds := profiles large
  have ew := (eps_pos p).le
  obtain ⟨diff,hact⟩ := wave_diff ht a c t
  obtain ⟨x,hx,hxt⟩ := hact h
  refine ⟨h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left diff ew) le_rfl).trans bounds.1),
    x,hx, (abs_sub_le u t x).trans ?_⟩
  have h₂ : |u-t| ≤ eps p * root E + rho E p / 2 := by
    have hu' : u = t + eps p * G a + R a := inv.symm.trans (fr a)
    rw [hu', show t + eps p * G a + R a - t = eps p * G a + R a by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (eps_pos p)]
    exact add_le_add (mul_le_mul_of_nonneg_left (wave_bound ht a t) ew) (hr a)
  have small : |u-t| ≤ 1/(2*root E^2) := by
    linarith only [h₂,bounds.1,bounds.2,rho_nn E p]
  refine (add_le_add small hxt).trans ?_
  have hj := root_pos E
  unfold radius
  field_simp
  norm_num

end LatinStrict
end
