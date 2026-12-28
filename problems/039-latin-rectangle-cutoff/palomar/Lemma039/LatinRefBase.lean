module

public import Lemma039.LatinRefSorted
public import Lemma039.LatinProfile

@[expose] public section

/-! Strip the realization-dependent correction from the inverse profile.
    The reference is shared by all rows of one class. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef
variable {E : Type*} [Fintype E] [DecidableEq E] {τ : E → E}
  {p : ℕ} {N : ℝ}

def baseF (p : ℕ) (f : Signal τ) (a : E) (u : ℝ) := u + eps p * f.G a u
def baseG (p : ℕ) (f : Signal τ) (a : E) := quant (baseF p f a)
def slope (p : ℕ) (K : ℝ) := 1 + eps p*K

theorem bound_step (p : ℕ) (f : Signal τ) (a : E) (u v : ℝ) (h : u ≤ v) :
    |baseF p f a v - baseF p f a u - (v-u)| ≤ eps p * f.K * (v-u) := by
  rw [show baseF p f a v - baseF p f a u - (v-u) = eps p * (f.G a v - f.G a u)
    by unfold baseF; ring,abs_mul,abs_of_pos (eps_pos p),mul_assoc]
  simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using
    mul_le_mul_of_nonneg_left (f.lip a u v) (eps_pos p).le

theorem slope_step (p : ℕ) (f : Signal τ) (a : E) (u v : ℝ)
    (_ : 0 ≤ u) (h : u ≤ v) (_ : v ≤ 1) :
    baseF p f a v - baseF p f a u ≤ slope p f.K*(v-u) := by
  unfold slope
  linarith only [(abs_le.mp (bound_step p f a u v h)).2]

theorem slope_nonneg (p : ℕ) (f : Signal τ) : 0 ≤ slope p f.K :=
  add_nonneg zero_le_one (mul_nonneg (eps_pos p).le f.nonneg)

theorem baseline (f : Signal τ) (hN : 0 ≤ N)
    (ok : eps p * scale f.K N ≤ 1/2) (a : E) :
    Quantile (baseF p f a) (baseG p f a) := by
  refine quant_pair _ ?_ ?_ ?_
  · simp [baseF,(f.ends a).1]
  · simp [baseF,(f.ends a).2]
  · intro u v _ huv _
    have he : eps p * f.K ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (by unfold LatinCalibration.scale; linarith only [hN]) (eps_pos p).le).trans ok
    have h := abs_le.mp ((bound_step p f a u v huv).trans
      (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr huv)))
    constructor <;> linarith only [h.1,h.2,huv]

theorem inverse_distance {F g : ℝ → ℝ} (h : Quantile F g)
    (u x : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    |x-g u| ≤ 2*|F x-u| := by
  obtain ⟨g0,g1,hg⟩ := h.inv u u0 u1
  rcases le_total x (g u) with lt|gt
  · rw [abs_of_nonpos (sub_nonpos.mpr lt)]
    linarith only [(h.slopes x (g u) x0 lt g1).1,hg,neg_le_abs (F x-u)]
  · rw [abs_of_nonneg (sub_nonneg.mpr gt)]
    linarith only [(h.slopes (g u) x g0 gt x1).1,hg,le_abs_self (F x-u)]

variable [Nonempty E] [Fact p.Prime]

theorem move_key (ht : Function.Involutive τ) (f : Signal τ) (hN : 0 ≤ N)
    (ok : eps p * scale f.K N ≤ 1/2) (i : E × Bool) (a : E)
    (u : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    |choice p f N i a u - baseG p f a u| ≤ 64*N/width p := by
  let x := choice p f N i a u
  obtain ⟨x0,x1,hx⟩ : 0 ≤ x ∧ x ≤ 1 ∧ profile p f N i a x = u :=
    ((balance ht f hN ok i).quantile a).inv u u0 u1
  refine (inverse_distance (baseline f hN ok a) u x u0 u1 x0 x1).trans ?_
  have b : |control x| ≤ 32*(1:ℝ) := by simpa only [mul_one] using control_bound x x0 x1
  have bound := scaled_displacement p (probe_bound τ hN i a) b
  have e : baseF p f a x-u = -((probe τ N i a/width p)*control x) := by
    unfold profile at hx
    unfold baseF
    linarith only [hx]
  rw [e,abs_neg]
  exact (mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

end LatinRef
end
