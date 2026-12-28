module

public import Lemma039.LatinDiscAlgebra
public import Lemma039.LatinDiscWindow

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def tv (z : ZMod p → ℂ) : ℝ := ∑ s, ‖z (s+1)-z s‖

def shiftDiff (z : ZMod p → ℂ) (k : ℕ) (s : ZMod p) := z s - z (s-k)

theorem diff_hat (z : ZMod p → ℂ) (k : ℕ) (i : ZMod p) :
    hat (shiftDiff z k) i = hat z i * (1 - chi p (-(i*k))) := by
  have hs : (∑ s, z (s-k) * chi p (-(i*s))) = (∑ s, z s * chi p (-(i*s))) * chi p (-(i*k)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (k:ZMod p)) (fun s => z (s-k) * chi p (-(i*s))),
      sum_mul]
    apply sum_congr rfl
    intro s _
    change z (s+k-k) * chi p (-(i*(s+k))) = _
    rw [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]
  simp only [hat, shiftDiff, sub_mul, sum_sub_distrib, hs]
  ring

theorem diff_tv (z : ZMod p → ℂ) (k : ℕ) :
    (∑ s, ‖shiftDiff z k s‖) ≤ k * tv z := by
  induction k with
  | zero => simp [shiftDiff]
  | succ k ih =>
    have hs := Equiv.sum_comp (Equiv.addLeft (-(k:ZMod p)-1)) (fun x => ‖z (x+1) - z x‖)
    change (∑ s, ‖z (-↑k-1+s+1) - z (-↑k-1+s)‖) = tv z at hs
    calc
      _ ≤ ∑ s, (‖shiftDiff z k s‖ + ‖z (-↑k-1+s+1) - z (-↑k-1+s)‖) := by
        apply sum_le_sum
        intro s _
        rw [shiftDiff, shiftDiff, Nat.cast_succ,
          show -↑k-1+s+1 = s-(k:ZMod p) by ring,
          show -↑k-1+s = s-((k:ZMod p)+1) by ring]
        rw [← sub_add_sub_cancel (z s) (z (s-k)) (z (s-((k:ZMod p)+1)))]
        exact norm_add_le _ _
      _ ≤ k * tv z + tv z := by rw [sum_add_distrib, hs]; exact add_le_add_left ih _
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

theorem diff_sq (z : ZMod p → ℂ) {M V : ℝ}
    (hM : ∀ s, ‖z s‖ ≤ M) (hV : tv z ≤ V) (k : ℕ) :
    (∑ i, ‖hat (shiftDiff z k) i‖^2) ≤ (2*M*(k*V))/(p:ℝ) := by
  have hm := (norm_nonneg _).trans (hM 0)
  rw [parseval]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2*M*(∑ s, ‖shiftDiff z k s‖) := by
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [shiftDiff, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((diff_tv z k).trans (mul_le_mul_of_nonneg_left hV (by positivity))) (by positivity)

theorem window_cs (z : ZMod p → ℂ) (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    (∑ i, ‖hat z i * window p k i‖)^2 ≤ (∑ i, ‖hat z i‖^2)*((p:ℝ)/k) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖hat z i‖) (fun i => ‖window p k i‖)
  rw [window_sq k hk hkp] at h
  simpa only [norm_mul] using h

theorem window_gap (z : ZMod p → ℂ) {M V : ℝ}
    (hM : ∀ s, ‖z s‖ ≤ M) (hV : tv z ≤ V) (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    (∑ i, ‖hat (shiftDiff z k) i * window p k i‖) ≤ M+V := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hv : 0 ≤ V := le_trans (sum_nonneg (fun _ _ => norm_nonneg _)) hV
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply le_of_sq_le_sq _ (by positivity)
  refine (window_cs _ k hk hkp).trans ?_
  calc
    _ ≤ 2*M*(k*V)/(p:ℝ)*((p:ℝ)/k) :=
      mul_le_mul_of_nonneg_right (diff_sq z hM hV k) (by positivity)
    _ = 2*M*V := by field_simp
    _ ≤ (M+V)^2 := by nlinarith [sq_nonneg M, sq_nonneg V]

end LatinDisc
