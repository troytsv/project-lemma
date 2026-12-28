module

public import Lemma039.LatinSCSignal
public import Lemma039.LatinSCVolume

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] {p m : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}

def charge (T : Finset (ZMod p)) (τ : E → E) (a c : E) (d e : ZMod m) (x y : ZMod p) :=
  ∑ j ∈ T, cost τ a c d e x y j

def localized (τ : E → E) (a c : E) (D A : ℝ) (x h : ZMod p) :=
  affCount (slit E p A) (halo p τ a c D) (x/h) 0

theorem charge_nn (T : Finset (ZMod p)) (τ : E → E) (a c : E) (d e : ZMod m)
    (x y : ZMod p) : 0 ≤ charge T τ a c d e x y :=
  sum_nonneg fun _ _ => cost_nn ..

variable [Nonempty E]

theorem majorant (h5 : 5 ≤ p) (T : Finset (ZMod p))
    (τ : E → E) (a c : E) (d e : ZMod m) (x y : ZMod p) :
    charge T τ a c d e x y ≤ 10000*(Fintype.card E:ℝ) +
      localized τ a c (arg d) (arg d+arg e) x (x+y) +
      localized τ a c (arg d) (arg d-arg e) x (x-y) + T.card * flag (y=x ∧ d=e) := by
  let V := halo p τ a c (arg d)
  have ww (A : ℝ) (s : ZMod p) :
      (∑ j ∈ T, way (narrow E p A) (slit E p A) V x s j) ≤
        4*((p:ℝ)*rho E p+1) + localized τ a c (arg d) A x s :=
    (way_sum ..).trans (add_le_add (band_card p A (rho_nn E p)) le_rfl)
  simp only [charge, cost, sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add (by
    linarith only [ww (arg d+arg e) (x+y),ww (arg d-arg e) (x-y),(strips E h5).1]) le_rfl

theorem localized_sq (h5 : 5 ≤ p) (hj : root E^2 ≤ (p:ℝ)) (T : Finset (ZMod p))
    (τ : E → E) (a c : E) (D A : ℝ) {x : ZMod p} (hx : x ≠ 0)
    {s : ZMod p → ZMod p} (hs : Function.Injective s) :
    (∑ y ∈ T, (localized τ a c D A x (s y))^2) ≤ budget E p :=
  (inject_sum T (slope_all hx hs)
    (fun r => (affCount (slit E p A) (halo p τ a c D) r 0)^2)
    (fun _ => sq_nonneg _)).trans (local_sq h5 hj τ a c D A)

omit [Nonempty E] [Fact p.Prime] in
private theorem constant_sq (x : ZMod p) (hx : x ∈ T) (d e : ZMod m) :
    (∑ y ∈ T, ((T.card:ℝ)*flag (y=x ∧ d=e))^2) =
      (T.card:ℝ)^2 * (if d=e then 1 else 0) := by
  rw [sum_eq_single_of_mem x hx]
  · by_cases eq : d=e <;> simp [flag,eq]
  · intro y _ hy
    simp [flag,hy]

private theorem four_sq {r u v w a : ℝ} (hr : 0 ≤ r) (h : r ≤ u+v+w+a) :
    r^2 ≤ 4*u^2 + 4*v^2 + 4*w^2 + 4*a^2 := by
  refine (pow_le_pow_left₀ hr h 2).trans ?_
  linarith only [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (u-a),sq_nonneg (v-w),
    sq_nonneg (v-a),sq_nonneg (w-a)]

theorem charge_sq (h5 : 5 ≤ p) (hj : root E^2 ≤ (p:ℝ))
    (hT : Transversal T) {x : ZMod p} (hx : x ∈ T)
    (τ : E → E) (a c : E) (d e : ZMod m) :
    (∑ y ∈ T, (charge T τ a c d e x y)^2) ≤
      4*T.card*(10000*(Fintype.card E:ℝ))^2 + 8*budget E p +
        4*(T.card:ℝ)^2 * (if d=e then 1 else 0) := by
  have s := localized_sq h5 hj T τ a c (arg d)
  have sp := s (arg d+arg e) (hT.ne_zero hx) (s := fun y => x+y)
    (fun _ _ h => add_left_cancel h)
  have sm := s (arg d-arg e) (hT.ne_zero hx) (s := fun y => x-y)
    (fun _ _ h => sub_right_inj.mp h)
  refine (sum_le_sum (s := T) fun y _ => four_sq (charge_nn ..)
    (majorant h5 T τ a c d e x y)).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,constant_sq x hx]
  linarith only [sp,sm]

end LatinStrict
end
