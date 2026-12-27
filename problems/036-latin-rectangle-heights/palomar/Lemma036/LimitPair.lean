module

public import Lemma036.LimitRows
public import Lemma036.LimitParent

@[expose] public section

open Finset LatinGrid LatinRectangle
noncomputable section
namespace LatinLimit
variable {n N k s : ℕ}

theorem gap (u v p q a : ℚ) (ha : 0 ≤ a) :
    abs (|u-v| - a*|p-q|) ≤ |u-a*(p+1/2)| + |v-a*(q+1/2)| := by
  rw [← abs_of_nonneg ha, ← abs_mul]
  rw [abs_of_nonneg ha]
  have h : (u-v) - a*(p-q) = (u-a*(p+1/2)) - (v-a*(q+1/2)) := by ring
  exact (abs_abs_sub_abs_le _ _).trans (by rw [h]; exact abs_sub _ _)

theorem dist_move (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N)
    (g : Fin n → Fin N) (x y : Fin n) :
    |distance (paint hk hkn P g) x y - n/(N:ℚ)*rowDist P (g x) (g y)| ≤
      ∑ i, (move hk hkn P g i x + move hk hkn P g i y) := by
  rw [distance,rowDist,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => gap ((paint hk hkn P g).pos i x).val
      ((paint hk hkn P g).pos i y).val (P i (g x)).val (P i (g y)).val
      (n/(N:ℚ)) (by positivity))

theorem center_shift [NeZero N] (k n : ℕ) :
    |n/(N:ℚ)*center k N - center k n| ≤ k/3*(1+n/(N:ℚ)) := by
  have hN : (0:ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : n/(N:ℚ)*center k N - center k n = k/3*(n/(N:ℚ)-1) := by
    unfold center
    field_simp
    ring
  rw [e,abs_mul,abs_of_nonneg (show 0 ≤ (k:ℚ)/3 by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    constructor <;> linarith [show 0 ≤ n/(N:ℚ) by positivity])) (by positivity)

theorem loss_move [NeZero N] (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N)
    (g : Fin n → Fin N) (x y : Fin n) :
    loss (paint hk hkn P g).pos x y ≤ n/(N:ℚ)*loss P (g x) (g y) +
      k/3*(1+n/(N:ℚ)) + ∑ i, (move hk hkn P g i x + move hk hkn P g i y) := by
  let u := distance (paint hk hkn P g) x y
  let v := n/(N:ℚ)*rowDist P (g x) (g y)
  let c := n/(N:ℚ)*center k N
  have he : |v-c| = n/(N:ℚ)*loss P (g x) (g y) := by
    dsimp only [v,c,loss]
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ n/(N:ℚ) by positivity)]
  have h₁ := (abs_triangle u v (center k n)).trans
    (add_le_add (dist_move hk hkn P g x y) (abs_triangle v c _))
  rw [he] at h₁
  change |u-center k n| ≤ _
  have h₂ : |c-center k n| ≤ k/3*(1+n/(N:ℚ)) := center_shift k n
  linarith only [h₁,h₂]

theorem pair_estimate [NeZero N] (hk : 2 ≤ k) (hkn : k ≤ n) (P : Layout k N)
    {x y : Fin n} (h : x ≠ y) (hs : 0 < s) (hn : n ≤ s^2) :
    avg (fun g => loss (paint hk hkn P g).pos x y) ≤
      n/(N:ℚ)*(2*raw P/N^2) + k*((s:ℚ)+4*k+3+2*(n/(N:ℚ))) := by
  refine (ave_mono (fun g => loss_move hk hkn P g x y)).trans ?_
  rw [ave_add,ave_add,ave_mul,ave_const,draw_pair P h,ave_sum]
  have m := sum_le_sum (s:=univ) (fun i _ =>
    add_le_add (mean_move hk hkn P i x hs hn) (mean_move hk hkn P i y hs hn))
  simp only [ave_add]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at m
  have hN : (1:ℚ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have d : center k N/N ≤ 2*(k:ℚ)/3 := by
    apply (div_le_iff₀ (show 0 < (N:ℚ) by linarith)).mpr
    unfold center
    linarith only [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℚ) k)]
  have hd := mul_le_mul_of_nonneg_left d (show 0 ≤ n/(N:ℚ) by positivity)
  linarith only [m,hd,Nat.cast_nonneg (α:=ℚ) k]

end LatinLimit
end
