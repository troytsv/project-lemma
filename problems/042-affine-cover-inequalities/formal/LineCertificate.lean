import LineMeeting

/-!
Integer certificates for one line followed by any number of point links.
Each floor is a lower estimate on the scaled coefficient b, justified before use.
-/
namespace CriticalJoin.Links
open Lines
set_option autoImplicit false
universe u w

/-- Index i represents the coefficient at r=i+4, scaled by D and rounded
down at every step. No real arithmetic is needed to evaluate this function. -/
def low (D i : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (4*D/21)
    (fun j p => let n := j+4; (D + n*(n-1)*p)/(n*(n+1)+1)) i

private theorem low_step (D p n : ℕ) (hn : 4 ≤ n)
    (prev : (p : ℝ) ≤ b n * D) :
    (((D+n*(n-1)*p)/(n*(n+1)+1) : ℕ) : ℝ) ≤ b (n+1) * D := by
  let den := n*(n+1)+1
  let y := (D+n*(n-1)*p)/den
  have hd : (den : ℝ) = P (n+1) := by
    unfold den P
    push_cast
    ring
  have trunc : (y : ℝ) * den ≤ (D : ℝ) + n * ((n-1 : ℕ) : ℝ) * p := by
    exact_mod_cast Nat.div_mul_le_self (D+n*(n-1)*p) den
  have h1 : 1 ≤ n := by omega
  rw [hd, Nat.cast_sub h1, Nat.cast_one] at trunc
  have h1r : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have step := mul_le_mul_of_nonneg_left prev
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h1r))
  change (y : ℝ) ≤ b (n+1) * D
  rw [b_next n hn]
  apply le_of_mul_le_mul_right _ (P_pos (n+1))
  rw [mul_right_comm _ (D : ℝ), div_mul_cancel₀ _ (P_pos (n+1)).ne']
  linarith only [trunc,step]

theorem low_le (D i : ℕ) : (low D i : ℝ) ≤ b (i+4) * D := by
  induction i with
  | zero =>
    have h : ((4*D/21 : ℕ) : ℝ) * 21 ≤ 4 * (D : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (4*D) 21
    change ((4*D/21 : ℕ) : ℝ) ≤ b 4 * D
    rw [b_four]
    linarith only [h]
  | succ i ih =>
    exact low_step D (low D i) (i+4) (by omega) ih

/-- Rule out z meetings. The first test fixes the sign when substituting
the lower estimate for b. All quantities in the test are natural numbers. -/
def Pass (D r v k t z : ℕ) : Prop :=
  z*(v-k) ≤ r*r*v ∧
  r*v*D + z*(v-k)*low D (r-4) < (t+1)*(v-k)*D + r*r*v*low D (r-4)

private theorem threshold {D r v m t d p z : ℕ}
    (line : ((t : ℝ)+1) * d ≤ a r * v + b r * m * d)
    (scale : (p : ℝ) ≤ b r * D)
    (sign : z*d ≤ r*r*v)
    (test : r*v*D + z*d*p < (t+1)*d*D + r*r*v*p) :
    z+1 ≤ m := by
  by_contra not_enough
  have hm : m ≤ z := by omega
  have small := Nat.mul_le_mul_right d hm
  have pos : 0 ≤ (r : ℝ)*r*v - (m : ℝ)*d :=
    sub_nonneg.mpr (by exact_mod_cast small.trans sign)
  have replace := mul_le_mul_of_nonneg_right scale pos
  have smaller : (m : ℝ)*d*p ≤ (z : ℝ)*d*p := by
    exact_mod_cast Nat.mul_le_mul_right p small
  have strict : (r : ℝ)*v*D + (z : ℝ)*d*p < ((t : ℝ)+1)*d*D + (r : ℝ)*r*v*p := by
    exact_mod_cast test
  rw [a, pow_two] at line
  have large := mul_le_mul_of_nonneg_right line (Nat.cast_nonneg D)
  linarith only [strict, smaller, replace, large]

variable {α : Type u} {ι : Type w} {D r v k t z : ℕ}

theorem seed (hr : 4 ≤ r) (exact_line : ExactLine α ι r)
    (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < v) (ok : Pass D r v k t z) :
    Lower α ι v k t (z+1) := by
  have scale := low_le D (r-4)
  rw [Nat.sub_add_cancel hr] at scale
  intro pop M B size seats all_t
  have h := schedule_line hr exact_line pop M B ht htk (hk.trans_eq size.symm) seats all_t
  rw [size, ← Nat.cast_sub hk.le] at h
  exact threshold h scale ok.1 ok.2

/-- The only line needed is for one chosen r at the bottom of the links. -/
theorem certificate (hr : 4 ≤ r) (exact_line : ExactLine α ι r)
    (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < v) (ok : Pass D r v k t z) (d : ℕ) :
    Lower α ι (v+d) (k+d) (t+d) (rise v k (z+1) d) :=
  iterate htk (seed hr exact_line ht htk hk ok) d

end CriticalJoin.Links
