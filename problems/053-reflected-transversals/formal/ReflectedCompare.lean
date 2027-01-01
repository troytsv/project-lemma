import ReflectedRates

/-! Compare the scaled line with every released line at uniform mass. -/
namespace Reflected
open CriticalJoin.Lines
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem gap {d : ℕ} (n m : ℝ) :
    a (d+1) * n + ((d : ℝ)+1) * b (d+1) * m - (vertex d * n + edge d * m) =
      (edge d - ((d : ℝ)+1) * b (d+1)) * (((d : ℝ)+1)*n - m) := by
  have old := normalize (d+1)
  rw [Nat.cast_succ] at old
  linarith only [congrArg (fun z : ℝ => z * n) old,
    congrArg (fun z : ℝ => z * n) (normalized d)]

theorem improve {d : ℕ} (hd : 4 ≤ d) {n m : ℝ} (inside : m < ((d : ℝ)+1)*n) :
    vertex d * n + edge d * m < a (d+1) * n + ((d : ℝ)+1) * b (d+1) * m := by
  apply sub_pos.mp
  rw [gap]
  exact mul_pos (drop hd) (sub_pos.mpr inside)

private theorem difference {j : ℕ} (hj : 4 ≤ j) (h : ℝ) :
    (a j + h * b j) - (a (j+1) + h * b (j+1)) = D (j+1) * (h - j) := by
  have e := line_gap (show 5 ≤ j+1 by omega) 1 h
  rw [Nat.succ_sub_one, Nat.cast_succ] at e
  linarith only [e]

theorem best {h r : ℕ} (hh : 4 ≤ h) (hr : 4 ≤ r) :
    a h + (h : ℝ) * b h ≤ a r + (h : ℝ) * b r := by
  rcases le_total h r with up | down
  · induction r, up using Nat.le_induction with
    | base => exact le_rfl
    | succ i ge ih =>
      refine le_trans (ih (by omega)) ?_
      have c : (h : ℝ) ≤ i := by exact_mod_cast ge
      have bound := mul_nonpos_of_nonneg_of_nonpos
        (D_pos (show 5 ≤ i+1 by omega)).le (sub_nonpos.mpr c)
      exact sub_nonpos.mp ((difference (show 4 ≤ i by omega) h).le.trans bound)
  · suffices stop : ∀ i, r ≤ i → i ≤ h →
        a i + (h : ℝ) * b i ≤ a r + (h : ℝ) * b r from stop h down le_rfl
    intro i ri
    induction i, ri using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ge ih =>
      intro last
      refine le_trans ?_ (ih (by omega))
      have c : (j : ℝ) ≤ h := by exact_mod_cast (show j ≤ h by omega)
      have bound := mul_nonneg (D_pos (show 5 ≤ j+1 by omega)).le (sub_nonneg.mpr c)
      exact sub_nonneg.mp (bound.trans (difference (show 4 ≤ j by omega) h).ge)

/-- Strict at balance against every index, without an asymptotic qualification. -/
theorem balanced {d : ℕ} (hd : 4 ≤ d) {r : ℕ} (hr : 4 ≤ r) :
    vertex d + edge d < a r + ((d : ℝ)+1)*b r := by
  have earlier := best (show 4 ≤ d+1 by omega) hr
  rw [Nat.cast_succ] at earlier
  have four : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have strict := improve hd (show (1 : ℝ) < ((d : ℝ)+1)*1 by linarith only [four])
  linarith only [earlier, strict]

theorem crosses :
    vertex 5 + edge 5 < 2 ∧ ∀ r : ℕ, 4 ≤ r → 2 < a r + 6*b r := by
  constructor
  · rw [small.2.2.1, small.2.2.2]
    norm_num
  · intro r hr
    have first := best (by decide : 4 ≤ 6) hr
    have value : b 6 = 607 / 4557 := by
      rw [b_next 5 (by decide), b_five]
      norm_num [P]
    have v : a 6 = 5490 / 4557 := by norm_num [a, value]
    rw [v, value] at first
    norm_num at first
    linarith only [first]

end Reflected
