module

public import Latin011.TailSum

@[expose] public section

/-! Ordered pair normalization for the two-row shortfall. -/
open Finset
open scoped BigOperators
open LatinRectangle
namespace LatinFullKernel

theorem ordered_abs_deviation {n : ℕ} (L : Rectangle 2 n) :
    (∑ u, ∑ v, |distance L u v - center 2 n|) =
      2 * imbalance L + center 2 n * n := by
  let f (i j : Fin n) := |distance L i j - center 2 n|
  let small (i j : Fin n) := if i < j then f i j else 0
  have e (i j) : f i j = small i j + small j i + (if i = j then center 2 n else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [small,h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [small,f,distance,abs_of_nonneg (show 0 ≤ center 2 n by unfold center; positivity)]
    · simp [small,h,ne_of_gt h,not_lt_of_ge h.le,f,distance_symm L i j]
  change (∑ u, ∑ v, f u v) = 2 * (∑ i, ∑ j, small i j) + _
  simp_rw [e, sum_add_distrib]
  rw [sum_comm (f := fun u v => small v u)]
  simp
  ring

theorem ordered_distance {n : ℕ} (L : Rectangle 2 n) :
    (∑ u, ∑ v, distance L u v) = 2 * ((n : ℚ)^3 - n) / 3 := by
  have ht (i : Fin 2) := LatinTail.tail_total (L.pos i) 0
  have hd (i : Fin 2) (u v : Fin n) : 0 ≤ LatinTail.rankDist (L.pos i) u v := abs_nonneg _
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, max_eq_left (hd _ _ _)] at ht
  simp only [distance, Fin.sum_univ_two, sum_add_distrib]
  change (∑ u, ∑ v, LatinTail.rankDist (L.pos 0) u v) +
    (∑ u, ∑ v, LatinTail.rankDist (L.pos 1) u v) = _
  linarith [ht 0, ht 1]

theorem normalized_shortfall_le {n : ℕ} (hn : 0 < n) (L : Rectangle 2 n) :
    (∑ u, ∑ v, max ((2 : ℚ)/3 - distance L u v / n) 0) / (n : ℚ)^2 ≤
      imbalance L / (n : ℚ)^3 + 2 * ((n : ℚ) + 1) / (3 * (n : ℚ)^2) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hc : (2 : ℚ)/3 * n ≤ center 2 n := by simp [center]; linarith
  have hpoint (u v : Fin n) :
      max ((2 : ℚ)/3 - distance L u v / n) 0 ≤
        ((|distance L u v - center 2 n| - (distance L u v - center 2 n)) / 2) / n := by
    apply (le_div_iff₀ hnq).mpr
    rw [max_mul_of_nonneg _ _ hnq.le, zero_mul, sub_mul, div_mul_cancel₀ _ hnq.ne']
    refine max_le ?_ ?_
    · linarith [le_abs_self (-(distance L u v - center 2 n)), abs_neg (distance L u v - center 2 n)]
    · linarith [le_abs_self (distance L u v - center 2 n)]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℚ)^2)).mpr
  apply (sum_le_sum fun u _ => sum_le_sum fun v _ => hpoint u v).trans
  simp_rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ordered_abs_deviation, ordered_distance]
  unfold center
  field_simp
  ring_nf
  exact le_rfl


/-- Linear interpolation of the mesh values, sampled at an integer rank distance. -/
def rankInterp (v : ℕ → ℚ) (q d : ℕ) : ℚ :=
  let u := ((d % q : ℕ) : ℚ) / q
  (1-u) * v (d/q) + u * v (d/q+1)

/-- The triangular difference distribution integrated against the linear interpolant. -/
def gridMoment (m : ℕ) (v : ℕ → ℚ) : ℚ :=
  (∑ i ∈ range m, ((((m : ℚ)-i)-1/3) * v i + (((m : ℚ)-i)-2/3) * v (i+1))) /
    (m : ℚ)^2

/-- Absolute difference between two natural rank indices. -/
def rankGap (i j : ℕ) : ℕ := i-j+(j-i)

theorem cast_rankGap (i j : ℕ) : (rankGap i j : ℚ) = |(i : ℚ)-j| := by
  by_cases h : i ≤ j
  · rw [rankGap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hj : j ≤ i := by omega
    rw [rankGap, Nat.sub_eq_zero_of_le hj, add_zero, Nat.cast_sub hj,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj))]

private theorem reverse_sub_sum (f : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ range n, f (n-j)) = ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, add_comm]
private theorem triangular_sum (f : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f (rankGap i j)) =
      2 * (∑ d ∈ range n, ((n : ℚ)-d) * f d) - n * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hi (i : ℕ) (h : i ∈ range n) :
        (∑ j ∈ range (n+1), f (rankGap i j)) =
        (∑ j ∈ range n, f (rankGap i j)) + f (n-i) := by
      have hil := mem_range.mp h
      rw [sum_range_succ, show rankGap i n = n-i by unfold rankGap; omega]
    rw [sum_congr rfl (fun i h => hi i h), sum_add_distrib, ih, sum_range_succ]
    have hrow := reverse_sub_sum f n
    have hlast : (∑ j ∈ range n, f (rankGap n j)) = ∑ j ∈ range n, f (j+1) := by
      rw [← hrow]
      exact sum_congr rfl (fun j h => by
        have := mem_range.mp h
        congr 1
        unfold rankGap
        omega)
    rw [hrow, hlast, show rankGap n n = 0 by simp [rankGap]]
    have hd : (∑ d ∈ range n, (((n+1 : ℕ) : ℚ)-d) * f d) =
        (∑ d ∈ range n, ((n : ℚ)-d) * f d) + ∑ d ∈ range n, f d := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by push_cast; ring)
    rw [sum_range_succ, hd]
    have hs : (∑ j ∈ range n, f (j+1)) + f 0 = (∑ j ∈ range n, f j) + f n := by
      rw [← sum_range_succ', ← sum_range_succ]
    push_cast
    linarith

private theorem block_sum (f : ℕ → ℚ) (m q : ℕ) :
    (∑ d ∈ range (m*q), f d) =
      ∑ i ∈ range m, ∑ r ∈ range q, f (i*q+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem residue_sums (q : ℕ) :
    (∑ r ∈ range q, (r : ℚ)) = (q : ℚ)*(q-1)/2 ∧
    (∑ r ∈ range q, (r : ℚ)^2) = (q : ℚ)*(q-1)*(2*q-1)/6 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    constructor
    · rw [sum_range_succ, ih.1]
      push_cast
      ring
    · rw [sum_range_succ, ih.2]
      push_cast
      ring

private theorem residue_cell (v : ℕ → ℚ) (q i : ℕ) (t : ℚ) (hq : 0 < q) :
    2 * (∑ r ∈ range q, ((q : ℚ)*t-r) * rankInterp v q (i*q+r)) =
      (q : ℚ)^2 * ((t-1/3)*v i + (t-2/3)*v (i+1)) +
      (q : ℚ) * (t*v i - (t-1)*v (i+1)) + (v i-v (i+1))/3 := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hs r (hr : r ∈ range q) :
      ((q : ℚ)*t-r) * rankInterp v q (i*q+r) =
        (q : ℚ)*t*v i +
        (r : ℚ) * (-(t+1)*v i+t*v (i+1)) +
        (r : ℚ)^2 * ((v i-v (i+1))/q) := by
    have hr' := mem_range.mp hr
    unfold rankInterp
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr']
    rw [Nat.mul_comm i q, Nat.mul_add_div hq, Nat.div_eq_of_lt hr', add_zero]
    field_simp
    ring
  rw [sum_congr rfl hs]
  simp only [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul,
    (residue_sums q).1, (residue_sums q).2]
  field_simp
  ring

private theorem telescoping (f : ℕ → ℚ) (m : ℕ) :
    (∑ i ∈ range m, (f i - f (i+1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

theorem rankInterp_mean (v : ℕ → ℚ) (m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    (∑ i : Fin (m*q), ∑ j : Fin (m*q), rankInterp v q (rankGap i.val j.val)) /
        ((m*q : ℕ) : ℚ)^2 =
      gridMoment m v + (v 0-v m)/(3*((m*q : ℕ) : ℚ)^2) := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have inner (i : ℕ) := Fin.sum_univ_eq_sum_range (fun j => rankInterp v q (rankGap i j)) (m*q)
  simp_rw [inner, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ range (m*q), rankInterp v q (rankGap i j)) (m*q)]
  rw [triangular_sum, block_sum, mul_sum]
  have hcell (i : ℕ) :
      2 * (∑ r ∈ range q, (((m*q : ℕ) : ℚ) - ((i*q+r : ℕ) : ℚ)) *
        rankInterp v q (i*q+r)) =
      (q : ℚ)^2 * ((((m : ℚ)-i)-1/3)*v i + (((m : ℚ)-i)-2/3)*v (i+1)) +
      (q : ℚ) * (((m : ℚ)-i)*v i - (((m : ℚ)-i)-1)*v (i+1)) +
      (v i-v (i+1))/3 := by
    have ht (r : ℕ) : (((m*q : ℕ) : ℚ) - ((i*q+r : ℕ) : ℚ)) =
        (q : ℚ)*((m : ℚ)-i)-r := by push_cast; ring
    simp_rw [ht]
    exact residue_cell v q i _ hq
  simp_rw [hcell, sum_add_distrib, ← mul_sum, ← sum_div]
  have htele : (∑ i ∈ range m, (((m : ℚ)-i)*v i - (((m : ℚ)-i)-1)*v (i+1))) =
      (m : ℚ)*v 0 := by
    have he (i : ℕ) : (((m : ℚ)-i)-1) = (m : ℚ)-((i+1 : ℕ) : ℚ) := by push_cast; ring
    simp_rw [he]
    rw [telescoping (fun i => ((m : ℚ)-i)*v i)]
    simp
  rw [htele, telescoping v]
  have hz : rankInterp v q 0 = v 0 := by simp [rankInterp]
  rw [hz]
  unfold gridMoment
  push_cast
  field_simp
  ring

theorem rankGap_lt {n : ℕ} (i j : Fin n) : rankGap i.val j.val < n := by
  have hi := i.isLt
  have hj := j.isLt
  unfold rankGap
  omega

theorem rankInterp_perm_mean (v : ℕ → ℚ) (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (p : Equiv.Perm (Fin (m*q))) :
    (∑ i : Fin (m*q), ∑ j : Fin (m*q), rankInterp v q (rankGap (p i).val (p j).val)) /
        ((m*q : ℕ) : ℚ)^2 =
      gridMoment m v + (v 0-v m)/(3*((m*q : ℕ) : ℚ)^2) := by
  let f (i j : Fin (m*q)) := rankInterp v q (rankGap i.val j.val)
  change (∑ i, ∑ j, f (p i) (p j)) / _ = _
  simp_rw [Equiv.sum_comp p (f _)]
  rw [Equiv.sum_comp p (fun i => ∑ j, f i j)]
  exact rankInterp_mean v m q hm hq

end LatinFullKernel
