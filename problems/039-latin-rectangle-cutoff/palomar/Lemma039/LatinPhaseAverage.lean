module

public import Lemma039.RawBounds

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {m : ℕ} [NeZero m]

theorem dvd_neg_val {d : ℕ} {x : ZMod m} (hd : d ∣ m) (hx : d ∣ x.val) :
    d ∣ (-x).val := by
  rw [ZMod.neg_val]
  split
  · exact dvd_zero _
  · exact Nat.dvd_sub hd hx

theorem content_neg_div (b : H m) : content m (rep b) ∣ content m (rep (-b)) := by
  let d := content m (rep b)
  have hd : d ∣ m := Nat.gcd_dvd_right _ _
  have h : d ∣ b.1.val.gcd b.2.val := Nat.gcd_dvd_left _ _
  exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_neg_val hd (dvd_trans h (Nat.gcd_dvd_left _ _)))
    (dvd_neg_val hd (dvd_trans h (Nat.gcd_dvd_right _ _)))) hd

theorem content_neg (b : H m) : content m (rep (-b)) = content m (rep b) :=
  Nat.dvd_antisymm (by simpa only [neg_neg] using content_neg_div (-b)) (content_neg_div b)

theorem L_neg {b : H m} : -b ∈ L m ↔ b ∈ L m := by
  rw [mem_L, content_neg, mem_L]

theorem sum_L_neg (f : H m → ℝ) :
    (∑ b ∈ L m, f (-b)) = ∑ b ∈ L m, f b := by
  refine sum_bij' (fun b _ => -b) (fun b _ => -b) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hb => L_neg.mpr hb
  · exact fun _ hb => L_neg.mpr hb
  · exact fun b _ => neg_neg b
  · exact fun b _ => neg_neg b
  · exact fun _ _ => rfl

theorem rowMean_congr {f g : H m → ℝ} (h : ∀ b ∈ L m, f b = g b) :
    rowMean m f = rowMean m g := by rw [rowMean,rowMean,sum_congr rfl h]

theorem rowMean_le {f g : H m → ℝ} (h : ∀ b ∈ L m, f b ≤ g b) :
    rowMean m f ≤ rowMean m g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem rowMean_abs {f : H m → ℝ} {c : ℝ} (h : ∀ b ∈ L m, |f b| ≤ c) :
    |rowMean m f| ≤ c := by
  rw [abs_le]
  exact ⟨(rowMean_const m (-c)).symm.le.trans (rowMean_le fun b hb => (abs_le.mp (h b hb)).1),
    (rowMean_le fun b hb => (abs_le.mp (h b hb)).2).trans (rowMean_const m c).le⟩

def times (p : ℕ) (a : H m) : H m := (p*a.1,p*a.2)

theorem theta_times (p : ℕ) (b a : H m) :
    Period ((p:ℝ)*theta b a) (theta b (times p a)) := by
  have h := arg_nat m (p*(dot b a).val)
  rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_div_assoc] at h
  rw [theta,theta,show dot b (times p a) = (p:ZMod m) * dot b a by
    simp only [dot,times]; ring]
  exact h

omit [NeZero m] in
theorem times_inj {p : ℕ} (h : p.Coprime m) :
    Function.Injective (times (m := m) p) := by
  have u := (ZMod.isUnit_iff_coprime p m).mpr h
  intro a c e
  exact Prod.ext (u.mul_right_inj.mp (congrArg Prod.fst e))
    (u.mul_right_inj.mp (congrArg Prod.snd e))

omit [NeZero m] in
theorem times_neg (p : ℕ) (a : H m) : times p (-a) = -times p a := by
  simp [times]

theorem scaled_kernel (p : ℕ) (b a c : H m) :
    kernel (p*theta b a) (p*theta b c) = K b (times p a) (times p c) := by
  rw [K,kernel,kernel,origin,origin,(theta_times p b a).folded_eq,
    (theta_times p b c).folded_eq]

theorem scaled_beta (p : ℕ) (b a c : H m) :
    beta (p*(theta b a - theta b c)) = beta (theta b (times p a - times p c)) := by
  rw [mul_sub]
  exact (((theta_times p b a).sub (theta_times p b c)).trans (theta_sub _ _ _)).beta_eq

def indicator (a c : H m) := (delta a c + delta a (-c)) / 3

theorem beta_diff_mean (a c : H m) :
    rowMean m (fun b => beta (theta b a - theta b c)) = delta a c / 6 := by
  simp only [(theta_sub _ _ _).beta_eq, primitive_mean, sub_eq_zero, delta]
  split <;> norm_num

theorem scaled_diff_mean (p : ℕ) (a c : H m) :
    rowMean m (fun b => beta (p*(theta b a - theta b c))) = delta (times p a) (times p c) / 6 := by
  simp only [scaled_beta, primitive_mean, sub_eq_zero, delta]
  split <;> norm_num

omit [NeZero m] in
theorem indicator_times {p : ℕ} (h : p.Coprime m) (a c : H m) :
    indicator (times p a) (times p c) = indicator a c := by
  simp only [indicator,delta,← times_neg,(times_inj h).eq_iff]

omit [NeZero m] in
theorem delta_times {p : ℕ} (h : p.Coprime m) (a c : H m) :
    delta (times p a) (times p c) = delta a c := by
  simp only [delta,(times_inj h).eq_iff]

end LatinPhase
end
