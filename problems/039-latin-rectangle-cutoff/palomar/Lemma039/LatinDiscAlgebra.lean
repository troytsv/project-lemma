module

public import Lemma039.LatinDiscCost

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

theorem hat_sum {α : Type*} (S : Finset α) (z : α → ZMod p → ℂ) (i : ZMod p) :
    hat (fun s => ∑ a ∈ S, z a s) i = ∑ a ∈ S, hat (z a) i := by
  simp only [hat, sum_mul, sum_div]
  exact sum_comm

theorem hat_scale (c : ℂ) (z : ZMod p → ℂ) (i : ZMod p) :
    hat (fun s => c * z s) i = c * hat z i := by
  simp only [hat, mul_assoc, ← mul_sum, ← mul_div_assoc]

theorem hat_atom (a i : ZMod p) :
    hat (fun s => chi p (a*s)) i = if i = a then 1 else 0 := by
  have q (s : ZMod p) : chi p (a*s) * chi p (-(i*s)) = chi p (s*(a-i)) := by
    rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg, mul_comm s a, mul_comm s i]
  simp only [hat, q, orth, sub_eq_zero]
  by_cases h : i = a
  · simp [h, p_ne p]
  · simp [h, Ne.symm h]

theorem mass_atom (a b : ZMod p) : mass (mode a b) = 1 := by
  have at1 (t i : ZMod p) :
      hat (fun s => mode a b s t) i = (if i = a then 1 else 0) * chi p (b*t) := by
    simp only [mode, AddChar.map_add_eq_mul, mul_comm _ (chi p (b*t))]
    rw [hat_scale _ (fun s => chi p (a*s)), hat_atom, mul_comm]
  simp only [mass, coeff, at1, hat_scale _ (fun t => chi p (b*t)), hat_atom,
    norm_mul, ← mul_sum, apply_ite norm, norm_one, norm_zero, sum_ite_eq', mem_univ,
    ite_true, mul_one]

theorem mass_sum {α : Type*} (S : Finset α) (z : α → ZMod p → ZMod p → ℂ) :
    mass (fun s t => ∑ a ∈ S, z a s t) ≤ ∑ a ∈ S, mass (z a) := by
  have hc (i j : ZMod p) :
      coeff (fun s t => ∑ a ∈ S, z a s t) i j = ∑ a ∈ S, coeff (z a) i j := by
    unfold coeff
    simp_rw [hat_sum S (fun a s => z a s _)]
    exact hat_sum S (fun a t => hat (fun s => z a s t) i) j
  unfold mass
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro j _
  rw [hc]
  exact norm_sum_le _ _

theorem mass_scale (c : ℂ) (g : ZMod p → ZMod p → ℂ) :
    mass (fun s t => c * g s t) = ‖c‖ * mass g := by
  simp only [mass, coeff, hat_scale, norm_mul, mul_sum]

theorem mass_add (f g : ZMod p → ZMod p → ℂ) :
    mass (fun s t => f s t + g s t) ≤ mass f + mass g := by
  have ha (z w : ZMod p → ℂ) (i : ZMod p) :
      hat (fun s => z s + w s) i = hat z i + hat w i := by
    simp only [hat, add_mul, sum_add_distrib, add_div]
  simp only [mass, coeff, ha, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => norm_add_le _ _))

theorem mass_mul (f g : ZMod p → ZMod p → ℂ) :
    mass (fun s t => f s t * g s t) ≤ mass f * mass g := by
  have aux (z : ZMod p → ZMod p → ℂ) {K : ℝ}
      (hm : ∀ i j, mass (fun s t => mode i j s t * z s t) ≤ K)
      (a : ZMod p → ZMod p → ℂ) :
      mass (fun s t => a s t * z s t) ≤ mass a * K := by
    refine lift_modes (fun b => mass (fun s t => b s t * z s t)) ?_ ?_ hm a
    · intro b
      simp only [sum_mul]
      exact mass_sum univ (fun k s t => b k s t * z s t)
    · intro c b
      simp only [mul_assoc, mass_scale]
  refine aux g ?_ f
  intro i j
  have hb (u v : ZMod p) : mass (fun s t => mode u v s t * mode i j s t) ≤ 1 := by
    have he : (fun s t => mode u v s t * mode i j s t) = mode (u+i) (v+j) := by
      funext s t
      rw [mode, mode, mode, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [he, mass_atom]
  simpa only [mul_one, mul_comm (mode i j _ _)] using aux (mode i j) hb g

def spectral (z : ZMod p → ℂ) := ∑ i, ‖hat z i‖

theorem mass_form (z : ZMod p → ℂ) (a b : ZMod p) :
    mass (fun s t => z (a*s+b*t)) ≤ spectral z := by
  have he : (fun s t => z (a*s+b*t)) = fun s t =>
      ∑ i, hat z i * mode (i*a) (i*b) s t := by
    funext s t
    rw [← inversion z (a*s+b*t)]
    simp only [mode, mul_add, mul_assoc]
  rw [he]
  apply le_trans (mass_sum univ (fun i s t => hat z i * mode (i*a) (i*b) s t))
  simp only [mass_scale, mass_atom, mul_one, spectral, le_refl]

end LatinDisc
