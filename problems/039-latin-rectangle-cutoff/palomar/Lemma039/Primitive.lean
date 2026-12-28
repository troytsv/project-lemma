module

public import Lemma039.WholeGrid
public import Lemma039.Jordan

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

theorem angleN_scale (a c e d : ℕ) (b : ℕ × ℕ) (he : 0 < e) :
    angleN (e*d) a c (scale e b) = angleN d a c b := by
  have ep : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
  simp only [angleN, scale]
  rw [show a * (e*b.1) + c * (e*b.2) = e * (a*b.1+c*b.2) by ring,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ ep]

theorem primitive_grid (a c : ℕ) (m : ℕ) (hm : 0 < m) :
    ∑ b ∈ prim m, beta (angleN m a c b) = if m ∣ a.gcd c then (B m:ℝ)/6 else 0 := by
  refine divisor_unique (fun j => ∑ b ∈ prim j, beta (angleN j a c b))
    (fun j => if j ∣ a.gcd c then (B j:ℝ)/6 else 0) ?_ m hm
  intro j hj
  have hg : 0 < content j (a,c) := Nat.gcd_pos_of_pos_right _ hj
  have hf : (j.divisors.filter fun d => d ∣ a.gcd c) = (content j (a,c)).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    rw [and_iff_left hj.ne', and_iff_left hg.ne']
    change (d ∣ j ∧ d ∣ a.gcd c) ↔ d ∣ (a.gcd c).gcd j
    rw [and_comm, ← Nat.dvd_gcd_iff]
  rw [← split_sum hj (fun d b => beta (angleN d a c b))
      (fun e d b he => congrArg beta (angleN_scale a c e d b he)),
      whole_box j hj, ← sum_filter, hf]
  simp only [div_eq_mul_inv, ← sum_mul, sum_card hg]

variable {m : ℕ} [NeZero m]

theorem rep_gcd_iff (a : H m) : m ∣ a.1.val.gcd a.2.val ↔ a = 0 := by
  rw [Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hx,hy⟩
    apply Prod.ext
    · exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hx (ZMod.val_lt _))
    · exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hy (ZMod.val_lt _))
  · rintro rfl
    simp

theorem primitive_sum (a : H m) :
    ∑ b ∈ L m, beta (theta b a) = if a = 0 then (B m:ℝ)/6 else 0 := by
  have hs := primitive_grid a.1.val a.2.val m (NeZero.pos m)
  simp only [rep_gcd_iff a] at hs
  rw [← hs, ← prim_sum (fun b => beta (theta b a))]
  apply sum_congr rfl
  intro b _
  have h := (angleN_theta m a.1.val a.2.val b).beta_eq
  rw [show (a.1.val,a.2.val) = rep a by rfl, res_rep] at h
  exact h.symm

def rowMean (m : ℕ) [NeZero m] (f : H m → ℝ) : ℝ := (∑ b ∈ L m, f b) / B m

theorem primitive_mean (a : H m) :
    rowMean m (fun b => beta (theta b a)) = if a = 0 then (1:ℝ)/6 else 0 := by
  have hn : (B m : ℝ) ≠ 0 := by exact_mod_cast (B_pos (NeZero.pos m)).ne'
  rw [rowMean,primitive_sum]
  split
  · field_simp
  · exact zero_div _

theorem rowMean_const (m : ℕ) [NeZero m] (x : ℝ) : rowMean m (fun _ => x) = x := by
  have hn : (B m : ℝ) ≠ 0 := by exact_mod_cast (B_pos (NeZero.pos m)).ne'
  rw [rowMean, sum_const, card_L, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem rowMean_add (f g : H m → ℝ) :
    rowMean m (fun b => f b + g b) = rowMean m f + rowMean m g := by
  rw [rowMean,rowMean,rowMean,sum_add_distrib,add_div]

theorem rowMean_sub (f g : H m → ℝ) :
    rowMean m (fun b => f b - g b) = rowMean m f - rowMean m g := by
  rw [rowMean,rowMean,rowMean,sum_sub_distrib,sub_div]

theorem rowMean_mul (t : ℝ) (f : H m → ℝ) :
    rowMean m (fun b => t * f b) = t * rowMean m f := by
  rw [rowMean,rowMean, ← mul_sum, mul_div_assoc]

theorem rowMean_div (t : ℝ) (f : H m → ℝ) :
    rowMean m (fun b => f b / t) = rowMean m f / t := by
  simp only [rowMean, div_eq_mul_inv, ← sum_mul]
  ring

end LatinPhase
end
