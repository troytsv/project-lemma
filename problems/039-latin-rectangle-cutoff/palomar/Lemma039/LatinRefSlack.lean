module

public import Lemma039.LatinRefActual

@[expose] public section

/-! Finite sufficient margins. B / C stays visible, and a fixed q suffices
    for any fixed numbers B < C. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef

variable {p m q : ℕ} [Fact p.Prime]

theorem eps_room {K η : ℝ} (hη : 0 ≤ η) (h : K^2 ≤ η^2*width p) :
    eps p*K ≤ η := by
  apply le_of_sq_le_sq _ hη
  rw [mul_pow]
  have d := wide p
  calc
    _ ≤ (1/width p)*K^2 := mul_le_mul_of_nonneg_right (eps_sq p) (sq_nonneg _)
    _ ≤ (1/width p)*(η^2*width p) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = η^2 := by field_simp

theorem rate_room (E : Type*) [Fintype E] {K η : ℝ} (hη : 0 ≤ η)
    (h : K^2 ≤ η^2*width p)
    (gap : (q:ℝ)*rate m E (1+η) ≤ q-1) :
    (q:ℝ)*rate m E (slope p K) ≤ q-1 := by
  apply le_trans _ gap
  unfold rate slope
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right (eps_room hη h) 1) (by positivity)) (by positivity)

theorem fixed_room (E : Type*) [Fintype E] (h : B m < Fintype.card E) :
    let C := (Fintype.card E:ℝ)
    2 ≤ 2 * Fintype.card E ∧ 0 < 1/(2*C) ∧
      2*C * rate m E (1+1/(2*C)) ≤ 2*C-1 := by
  dsimp only
  have hp : (0:ℝ) < (Fintype.card E:ℝ) := by exact_mod_cast (show 0 < Fintype.card E by omega)
  have hh : (B m:ℝ) + 1 ≤ Fintype.card E := by exact_mod_cast (Nat.succ_le_of_lt h)
  refine ⟨by omega,by positivity,?_⟩
  unfold rate
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_left hh hp.le]

theorem two_thirds (E : Type*) [Fintype E] (h : 3*B m = 2*Fintype.card E)
    (hc : 0 < Fintype.card E) :
    4*rate m E (1+1/8) = 4-1 := by
  have hp : (0:ℝ) < Fintype.card E := by exact_mod_cast hc
  have eq : 3*(B m:ℝ) = 2*(Fintype.card E:ℝ) := by exact_mod_cast h
  unfold rate
  field_simp
  linarith only [eq]

/-- At most 2910 C² in the three-interval charge. This hypothesis on s
works in particular at fixed C with q = 2C and s at least C. -/
theorem space_room (E : Type*) [Fintype E] {s : ℕ}
    (h : B m < Fintype.card E) (hs : Fintype.card E ^ 2 ≤ 45*q*s) :
    3*(4*(B m:ℝ)+2*pad E (marginN E)) ≤ 131072*(q:ℝ)*s := by
  have hb : (B m:ℝ) ≤ Fintype.card E := by exact_mod_cast h.le
  have he : (1:ℝ) ≤ Fintype.card E := by exact_mod_cast (show 1 ≤ Fintype.card E by omega)
  have he' := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))
  have hh : (Fintype.card E:ℝ)^2 ≤ 45*q*s := by exact_mod_cast hs
  unfold pad marginN
  linarith only [hb,he',hh,show 0 ≤ (q:ℝ)*s by positivity]

/-- No positive relative rise is available at equality in the density allowance. -/
theorem saturated (E : Type*) [Fintype E] (hB : 0 < B m)
    (h : Fintype.card E = B m + 1) {y : ℝ} (hy : 0 < y) :
    (Fintype.card E:ℝ) - 1 < (Fintype.card E:ℝ)*rate m E (1+y) := by
  have hp : (0:ℝ) < Fintype.card E := by exact_mod_cast (show 0 < Fintype.card E by omega)
  have e : (Fintype.card E:ℝ) = (B m:ℝ)+1 := by exact_mod_cast h
  rw [rate, ← mul_assoc,mul_div_cancel₀ _ hp.ne']
  linarith only [e,mul_pos (show (0:ℝ) < B m by exact_mod_cast hB) hy]

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {k n s t : ℕ} [NeZero m] {T : Finset (ZMod p)}

/-- A sufficient density test independent of the field except for one lower bound. -/
theorem repair_with_margin (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    {η : ℝ} (hη : 0 ≤ η) (big : lipK E ^ 2 ≤ η^2*width p)
    (gap : (q:ℝ)*rate m E (1+η) ≤ q-1)
    (space : 3*(4*(B m:ℝ)+2*pad E (marginN E)) ≤ 131072*(q:ℝ)*s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4*LatinGrid.width q s ≤ n)
    (hn : n ≤ 2^(6*s-1)) (ht' : 0 < t) (hk : k ≤ t^2) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRepair.Good P R t (LatinGrid.width q s) :=
  realized_repair ht hp z neg hT r c draw P order
    (rate_room E hη big gap) space hq hs hw hn ht' hk

end LatinRef
end
