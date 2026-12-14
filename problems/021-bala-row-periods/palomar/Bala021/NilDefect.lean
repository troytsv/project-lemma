module

public import Bala021.UnitPeriod

@[expose] public section

namespace BalaPilot
variable {R : Type*} [CommRing R] [IsLocalRing R] {c : R} {t n : ℕ}

private theorem add_small {x y : R} (hu : IsUnit x) (hn : ¬ IsUnit c)
    (hd : c ∣ y) : IsUnit (x+y) := by
  have h : IsUnit ((x+y)+(-y)) := by simpa using hu
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h' | h'
  · exact h'
  · have hy : IsUnit y := by simpa using h'.neg
    obtain ⟨z,rfl⟩ := hd
    exact (hn (isUnit_of_mul_isUnit_left hy)).elim

omit [IsLocalRing R] in
theorem defect (c : R) (t n : ℕ) :
    row (c^t) c (n+1) + row (c^t) c n =
      c^(t*n) * row (c^t) c n + c^(n+t*n.choose 2) := by
  rw [step, weight, ← pow_mul, ← pow_mul, ← pow_add]
  ring

theorem row_unit (ht : 0 < t) (hn : ¬ IsUnit c) {n : ℕ} (h : 0 < n) :
    IsUnit (row (c^t) c n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp [row, weight]
    have hu := ih (Nat.pos_of_ne_zero hz)
    have hd : c ∣ row (c^t) c (n+1) + row (c^t) c n := by
      rw [defect]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.mul_ne_zero ht.ne' hz)) _)
        (dvd_pow_self _ (by omega))
    have hh := add_small hu.neg hn hd
    simpa [← add_assoc, add_comm, add_left_comm] using hh

private theorem lower_term {x y : R} (hu : IsUnit x) (hn : ¬ IsUnit c)
    {i j : ℕ} (h : i < j) :
    c^i*x + c^j*y = 0 ↔ c^i = 0 := by
  have hh : IsUnit (x+c^(j-i)*y) :=
    add_small hu hn (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  rw [← hh.mul_left_eq_zero (a := c^i), mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le]

def test (t : ℕ) (c : R) (n : ℕ) : R :=
  if t = 1 ∧ n = 1 then 2*c else
  if t = 2 ∧ n = 2 then c^5 else c^(min (t*n) (n+t*n.choose 2))

private theorem choose_large (n : ℕ) (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    exact Nat.add_le_add_left (Nat.choose_pos (show 2 ≤ n by omega)) n

theorem defect_iff (ht : 0 < t) (hn : ¬ IsUnit c) (h : 0 < n) :
    row (c^t) c (n+1) + row (c^t) c n = 0 ↔ test t c n = 0 := by
  rw [defect]
  unfold test
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp [row, weight, two_mul]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    have hu : IsUnit (c+1) := add_comm (1:R) c ▸ add_small isUnit_one hn (dvd_refl c)
    have h2 : row (c^2) c 2 = c^2-1+c := by
      rw [show 2 = 1+1 from rfl, step]
      simp [row, weight]
    rw [h2, ← hu.mul_left_eq_zero (a := c^5)]
    change c^4 * (c^2-1+c) + c^4 = 0 ↔ _
    ring_nf
  · rename_i ne1 ne2
    have hh : t*n ≠ n+t*n.choose 2 := by
      by_cases h1 : n = 1
      · subst n
        simp at ne1 ⊢
        exact ne1
      by_cases h2 : n = 2
      · subst n
        change t*2 ≠ 2+t*1
        omega
      have h3 := Nat.mul_le_mul_left t (choose_large n (by omega))
      omega
    have hu := row_unit ht hn h
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · rw [min_eq_left hlt.le]
      simpa only [mul_one] using (lower_term (y := (1:R)) hu hn hlt)
    · rw [min_eq_right hgt.le, add_comm]
      simpa only [mul_one] using (lower_term (y := row (c^t) c n) isUnit_one hn hgt)

end BalaPilot
