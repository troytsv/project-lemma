module

public import Latin011.Capped

@[expose] public section

/-! Exact total contribution of rank differences above a prescribed integer cap. -/
open Finset
open scoped BigOperators
namespace LatinTail

private theorem triangle_base (a : ℕ) :
    2 * (∑ j ∈ range a, ((a-j : ℕ) : ℚ)) = (a : ℚ)*(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have e : (∑ j ∈ range a, ((a+1-j : ℕ) : ℚ)) =
        (∑ j ∈ range a, ((a-j : ℕ) : ℚ)) + a := by
      have f : (∑ j ∈ range a, ((a+1-j : ℕ) : ℚ)) =
          ∑ j ∈ range a, (((a-j : ℕ) : ℚ) + 1) := by
        apply sum_congr rfl
        intro j hj
        rw [show a+1-j=(a-j)+1 by have := mem_range.mp hj; omega, Nat.cast_add, Nat.cast_one]
      rw [f,sum_add_distrib]; simp
    rw [e, show a+1-a=1 by omega]
    push_cast
    linarith

private theorem triangle (a n : ℕ) (ha : a ≤ n) :
    2 * (∑ j ∈ range n, ((a-j : ℕ) : ℚ)) = (a : ℚ)*(a+1) := by
  nth_rw 1 [show n=a+(n-a) by omega]
  rw [sum_range_add, show (∑ j ∈ range (n-a), ((a-(a+j) : ℕ) : ℚ)) = 0 by simp]
  simpa using triangle_base a

def positive (h i j : ℕ) : ℚ := ((i-h-j : ℕ) : ℚ)

private theorem directed (n h : ℕ) :
    6*(∑ i ∈ range n, ∑ j ∈ range n, positive h i j) =
      ((n-h : ℕ) : ℚ)^3 - ((n-h : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have e : (∑ i ∈ range n, ∑ j ∈ range (n+1), positive h i j) =
        ∑ i ∈ range n, ∑ j ∈ range n, positive h i j := by
      apply sum_congr rfl
      intro i hi
      rw [sum_range_succ]
      have hh : i-h-n=0 := by have := mem_range.mp hi; omega
      simp [positive,hh]
    rw [e]
    have htri := triangle (n-h) (n+1) (by omega)
    unfold positive at *
    by_cases hh : h ≤ n
    · rw [show n+1-h=(n-h)+1 by omega, Nat.cast_add, Nat.cast_one]
      linarith
    · have h0 : n-h=0 := by omega
      have h1 : n+1-h=0 := by omega
      rw [h1]; rw [h0] at ih htri
      simpa [h0] using ih

private theorem positive_split (a b h : ℕ) :
    max (|(a : ℚ) - b| - h) 0 = positive h a b + positive h b a := by
  unfold positive
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, this b a (by omega), add_comm]
  have ha : b-h-a=0 := by omega
  rw [ha,Nat.cast_zero,add_zero,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
  by_cases hb : h+b ≤ a
  · rw [Nat.cast_sub (by omega : b ≤ a-h),Nat.cast_sub (by omega : h ≤ a),
      max_eq_left (by linarith [show (h : ℚ)+b ≤ a by exact_mod_cast hb])]
    ring
  · rw [show a-h-b=0 by omega,Nat.cast_zero,max_eq_right (by
      linarith [show (a : ℚ) ≤ h+b by exact_mod_cast (show a ≤ h+b by omega)])]

theorem tail_total {n : ℕ} (p : Equiv.Perm (Fin n)) (h : ℕ) :
    3*(∑ u, ∑ v, max (rankDist p u v - h) 0) =
      ((n-h : ℕ) : ℚ)^3 - ((n-h : ℕ) : ℚ) := by
  let f (i j : Fin n) := max (|(i.val : ℚ) - j.val| - h) 0
  change 3*(∑ u, ∑ v, f (p u) (p v)) = _
  simp_rw [Equiv.sum_comp p (f _)]
  rw [Equiv.sum_comp p (fun u => ∑ v, f u v)]
  unfold f
  simp_rw [positive_split, sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin n => positive h j.val i.val)]
  have inner (i : ℕ) := Fin.sum_univ_eq_sum_range (fun j => positive h i j) n
  simp_rw [inner, Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, positive h i j) n]
  linarith [directed n h]

end LatinTail
