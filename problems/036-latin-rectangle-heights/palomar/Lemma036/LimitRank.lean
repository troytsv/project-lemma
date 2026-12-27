module

public import Lemma036.RankBit

@[expose] public section

/-!
Draws are independent, even when several select the same label.
Compare the zero-based rank with the midpoint of its parent's cell.
-/
open Finset LatinGrid
noncomputable section
namespace LatinLimit

variable {n N s : ℕ}

def rankRow (P : Equiv.Perm (Fin N)) (g : Fin n → Fin N) :=
  sorted (fun x => (P (g x)).val)

def before (P : Equiv.Perm (Fin N)) (x : Fin n) (p : Fin N) (z : Fin n) (q : Fin N) : ℚ :=
  if (P q).val < (P p).val + tie x z then 1 else 0

theorem below_count (d : ℕ) (hd : d ≤ N) :
    #{q : Fin N | q.val < d} = d := by
  rw [← Nat.card_Iio d]
  apply card_bij (fun q _ => q.val)
  · simp
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    rw [mem_Iio] at hi
    exact ⟨⟨i,hi.trans_le hd⟩, by simp [hi], rfl⟩

theorem before_mean (P : Equiv.Perm (Fin N)) (x : Fin n) (p : Fin N) (z : Fin n) :
    avg (before P x p z) = ((P p).val + (tie x z : ℚ))/N := by
  let a := (P p).val + tie x z
  have ha : a ≤ N := by
    have := (P p).isLt
    unfold a tie
    split <;> omega
  let f (q : Fin N) : ℚ := if q.val < a then 1 else 0
  change avg (fun q => f (P q)) = _
  rw [← ave_perm P f]
  simp only [avg, f, sum_boole, below_count a ha, Fintype.card_fin]
  simp only [a,Nat.cast_add]

theorem bias (P : Equiv.Perm (Fin N)) (x : Fin n) (p : Fin N) :
    |(∑ z, avg (before P x p z)) - n/(N:ℚ)*((P p).val+1/2)| ≤ n/(N:ℚ)/2 := by
  have eq : n/(N:ℚ)*((P p).val+1/2) = ∑ _z : Fin n, (((P p).val:ℚ)+1/2)/N := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [eq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z : Fin n, (1/2:ℚ)/N := by
      apply sum_le_sum
      intro z _
      have nn : |(N:ℚ)| = N := abs_of_nonneg (Nat.cast_nonneg _)
      rw [before_mean, ← sub_div, add_sub_add_left_eq_sub, abs_div, nn]
      unfold tie
      split <;> norm_num
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem fix_one (P : Equiv.Perm (Fin N)) (x : Fin n) (p : Fin N) (g : Fin n → Fin N) :
    |((rankRow P (Function.update g x p) x).val:ℚ) - ∑ z, before P x p z (g z)| ≤ 1 := by
  rw [rankRow, sorted_val, ← sum_sub_distrib, sum_eq_single_of_mem x (mem_univ x)]
  · simp only [before,Function.update_self]
    split_ifs <;> norm_num
  · intro z _ hz
    rw [Function.update_self,Function.update_of_ne hz,before,sub_self]

variable [NeZero N]

theorem quarter (f : Fin N → ℚ) (hf : ∀ q, f q = 0 ∨ f q = 1) :
    variance f ≤ (1/2:ℚ)^2 := by
  have eq : variance f = variance (fun a => f a - 1/2) := by
    unfold variance
    simp only [ave_sub,ave_const,sub_sub_sub_cancel_right]
  rw [eq]
  apply var_le_sq
  intro q
  rcases hf q with h|h <;> rw [h] <;> norm_num

theorem fluctuation (P : Equiv.Perm (Fin N)) (x : Fin n) (p : Fin N)
    (hs : 0 < s) (hn : n ≤ s^2) :
    avg (fun g : Fin n → Fin N =>
      |(∑ z, before P x p z (g z)) - ∑ z, avg (before P x p z)|) ≤ (s:ℚ)/2 := by
  let f := before P x p
  let c (g : Fin n → Fin N) := (∑ z, f z (g z)) - ∑ z, avg (f z)
  have v : avg (fun g => (c g)^2) ≤ (n:ℚ) * (1/2:ℚ)^2 := by
    simp only [c, ← sum_sub_distrib,indep_var]
    refine (sum_le_sum (s:=univ) fun z _ => quarter (f z) ?_).trans_eq ?_
    · intro q
      unfold f before
      split <;> simp
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h1 := abs_from_sq c ((s:ℚ)/2)
  have h2 : (n:ℚ) ≤ (s:ℚ)^2 := by exact_mod_cast hn
  change avg (fun g => |c g|) ≤ _
  apply (mul_le_mul_iff_right₀ (show 0 < (s:ℚ) by positivity)).mp
  linarith only [v,h1,h2]

/-- Conditioning on x uses the finite resampling identity. -/
theorem rank_error (P : Equiv.Perm (Fin N)) (x : Fin n) (hs : 0 < s) (hn : n ≤ s^2) :
    avg (fun g : Fin n → Fin N =>
      |((rankRow P g x).val:ℚ) - n/(N:ℚ)*((P (g x)).val+1/2)|) ≤
      1 + n/(N:ℚ)/2 + (s:ℚ)/2 := by
  rw [resample x]
  apply ave_le
  intro p
  simp only [Function.update_self]
  let u (g : Fin n → Fin N) := ∑ z, before P x p z (g z)
  let μ := ∑ z, avg (before P x p z)
  let t := n/(N:ℚ)*((P p).val+1/2)
  have h (g : Fin n → Fin N) :
      |((rankRow P (Function.update g x p) x).val:ℚ) - t| ≤ 1 + |u g - t| :=
    (abs_triangle _ (u g) _).trans (add_le_add_left (fix_one P x p g) _)
  refine (ave_mono h).trans ?_
  rw [ave_add,ave_const]
  have ht := (avg_triangle u μ t).trans
    (add_le_add (fluctuation P x p hs hn) (bias P x p))
  linarith only [ht]

end LatinLimit
end
