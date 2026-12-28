module

public import Lemma039.LatinDiscModes

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def packet (R : Finset (ZMod p)) (g : ZMod p → ZMod p → ℂ) : ℝ :=
  ∑ r ∈ R, ‖err r g‖

theorem err_sum {ι : Type*} (A : Finset ι) (r : ZMod p) (f : ι → ZMod p → ZMod p → ℂ) :
    err r (fun s t => ∑ a ∈ A, f a s t) = ∑ a ∈ A, err r (f a) := by
  have swap (s : ZMod p) : (∑ t, ∑ a ∈ A, f a s t) = ∑ a ∈ A, ∑ t, f a s t :=
    sum_comm
  simp only [err, swap, sum_div]
  rw [sum_sub_distrib]
  congr 1 <;> exact sum_comm

theorem err_scale (r : ZMod p) (c : ℂ) (f : ZMod p → ZMod p → ℂ) :
    err r (fun s t => c * f s t) = c * err r f := by
  simp only [err, ← mul_sum, mul_sub, ← mul_div_assoc]

theorem packet_sum {ι : Type*} (R : Finset (ZMod p)) (A : Finset ι)
    (f : ι → ZMod p → ZMod p → ℂ) :
    packet R (fun s t => ∑ a ∈ A, f a s t) ≤ ∑ a ∈ A, packet R (f a) := by
  unfold packet
  rw [sum_comm (s := A)]
  apply sum_le_sum
  intro r _
  rw [err_sum]
  exact norm_sum_le _ _

theorem packet_scale (R : Finset (ZMod p)) (c : ℂ) (f : ZMod p → ZMod p → ℂ) :
    packet R (fun s t => c * f s t) = ‖c‖ * packet R f := by
  simp only [packet, err_scale, norm_mul, mul_sum]

theorem lift_modes (P : (ZMod p → ZMod p → ℂ) → ℝ) {K : ℝ}
    (hP : ∀ f : ZMod p → ZMod p → ZMod p → ℂ,
      P (fun s t => ∑ a, f a s t) ≤ ∑ a, P (f a))
    (hc : ∀ c : ℂ, ∀ f, P (fun s t => c * f s t) = ‖c‖ * P f)
    (hm : ∀ i j, P (mode i j) ≤ K) (g : ZMod p → ZMod p → ℂ) :
    P g ≤ mass g * K := by
  have ex : g = fun s t => ∑ i, ∑ j, coeff g i j * mode i j s t := by
    funext s t
    exact (expansion g s t).symm
  conv_lhs => rw [ex]
  simp only [mass, sum_mul]
  refine le_trans (hP (fun i s t => ∑ j, coeff g i j * mode i j s t)) (sum_le_sum ?_)
  intro i _
  refine le_trans (hP (fun j s t => coeff g i j * mode i j s t)) (sum_le_sum ?_)
  intro j _
  rw [hc (coeff g i j) (mode i j)]
  exact mul_le_mul_of_nonneg_left (hm i j) (norm_nonneg _)

theorem packet_bound (R : Finset (ZMod p)) (w : ZMod p → ZMod p → ℂ) {K : ℝ}
    (h : ∀ i j, packet R (fun s t => w s t * mode i j s t) ≤ K)
    (g : ZMod p → ZMod p → ℂ) :
    packet R (fun s t => w s t * g s t) ≤ mass g * K := by
  refine lift_modes (fun f => packet R (fun s t => w s t * f s t)) ?_ ?_ h g
  · intro f
    simp only [mul_sum]
    exact packet_sum R _ (fun i s t => w s t * f i s t)
  · intro c f
    simp_rw [mul_left_comm (w _ _) c]
    exact packet_scale R c _

theorem pure_bound (R : Finset (ZMod p)) (g : ZMod p → ZMod p → ℂ) :
    packet R g ≤ mass g := by
  simpa only [mul_one] using
    lift_modes (packet R) (packet_sum R univ) (packet_scale R) (pure_one R) g

theorem first_bound (R : Finset (ZMod p)) (g : ZMod p → ZMod p → ℂ)
    (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    packet R (fun s t => z s * g s t) ≤ mass g * (Real.sqrt R.card * M) :=
  packet_bound R (fun s _ => z s) (fun i j => first_one R i j z hz) g

theorem second_bound (R : Finset (ZMod p)) (hR : ∀ r ∈ R, r ≠ 0)
    (g : ZMod p → ZMod p → ℂ) (z : ZMod p → ℂ) {M : ℝ} (hz : ∀ s, ‖z s‖ ≤ M) :
    packet R (fun s t => z t * g s t) ≤ mass g * (Real.sqrt R.card * M) :=
  packet_bound R (fun _ t => z t) (fun i j => second_one R hR i j z hz) g

end LatinDisc
