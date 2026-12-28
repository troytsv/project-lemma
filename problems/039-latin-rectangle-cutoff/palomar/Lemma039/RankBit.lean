module

public import Lemma039.Spacing

@[expose] public section

open Finset
namespace LatinGrid
variable {k m n : ℕ} [NeZero m]

def rankBit (x : Fin n) (p : Route m) (j : ZMod m) (z : Fin n) (q : Route m) : ℚ :=
  if tier q j < tier p j + tie x z then 1 else 0

theorem bit_mean (x : Fin n) (p : Route m) (j : ZMod m) (z : Fin n) :
    avg (rankBit x p j z) = ((tier p j:ℚ) + tie x z)/m := by
  let c (l : ZMod m) := if l = j then (1:ℚ) else 0
  have eq : rankBit x p j z = cutValue x p c z := by
    funext q
    rw [single_eq,sum_eq_single_of_mem j (mem_univ _)]
    · simp [rankBit,c]
    · intro l _ h
      simp [c,h]
  have h : avg (cutValue x p c z) = baseline (cutset x z p) c :=
    mean_score _ c (fun a : (ZMod m)ˣ => (a:ZMod m))
  rw [eq,h,baseline]
  simp [c]
  rw [cutset,initial_card _ (cut_valid x z p j),Nat.cast_add]

theorem bit_bias (x : Fin n) (p : Route m) (j : ZMod m) :
    |(∑ z, avg (rankBit x p j z)) - idealPoint n p j| ≤ n / (m:ℚ) := by
  have eq : idealPoint n p j = ∑ _z : Fin n, ((tier p j:ℚ)/m) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,idealPoint]
    ring
  rw [eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z : Fin n, (1:ℚ)/m := by
      apply sum_le_sum
      intro z _
      rw [bit_mean,← sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by unfold tie; split <;> norm_num) (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

omit [NeZero m] in
theorem rank_update (x : Fin n) (p : Route m) (j : ZMod m) (g : Draw m n) :
    |((placed (Function.update g x p) j x).val:ℚ) -
      ∑ z, rankBit x p j z (g z)| ≤ 1 := by
  rw [placed, sorted_val, ← sum_sub_distrib, sum_eq_single_of_mem x (mem_univ x)]
  · simp only [rankBit,Function.update_self]
    split_ifs <;> norm_num
  · intro z _ hz
    rw [Function.update_self,Function.update_of_ne hz,rankBit,sub_self]

theorem centered_bits (x : Fin n) (p : Route m) (j : ZMod m) (hk : 0 < k) :
    avg (fun g : Draw m n =>
      |(∑ z, rankBit x p j z (g z)) - ∑ z, avg (rankBit x p j z)|) ≤
        (n+(k:ℚ)^2)/(2*k) := by
  let f := rankBit x p j
  let c (g : Draw m n) := (∑ z, f z (g z)) - ∑ z, avg (f z)
  have v : avg (fun g => (c g)^2) ≤ n := by
    simp only [c, ← sum_sub_distrib,indep_var]
    calc
      _ ≤ ∑ _z : Fin n, (1:ℚ)^2 := by
        apply sum_le_sum
        intro z _
        exact var_le_sq _ fun a => by unfold f rankBit; split <;> norm_num
      _ = _ := by simp
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (abs_from_sq c k).trans (add_le_add_left v _)

theorem rank_expected (x : Fin n) (j : ZMod m) (hk : 0 < k) :
    avg (fun g : Draw m n => |((placed g j x).val:ℚ) - idealPoint n (g x) j|) ≤
    1 + n/(m:ℚ) + (n+(k:ℚ)^2)/(2*k) := by
  rw [resample x]
  apply ave_le
  intro p
  simp only [Function.update_self]
  let u (g : Draw m n) := ∑ z, rankBit x p j z (g z)
  let μ := ∑ z, avg (rankBit x p j z)
  have h (g : Draw m n) : |((placed (Function.update g x p) j x).val:ℚ) -
      idealPoint n p j| ≤ 1 + |u g - idealPoint n p j| :=
    (abs_triangle _ (u g) _).trans (add_le_add_left (rank_update x p j g) _)
  refine (ave_mono h).trans ?_
  rw [ave_add,ave_const]
  have ht := (avg_triangle u μ (idealPoint n p j)).trans
    (add_le_add (centered_bits x p j hk) (bit_bias x p j))
  linarith only [ht]

end LatinGrid
