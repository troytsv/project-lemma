module

public import Bala021.NilDefect
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace BalaPilot
open Finset
variable {R : Type*} [CommRing R] {c b : R} {t n a m e : ℕ}

noncomputable def nilStart (t a : ℕ) (c : R) : ℕ := by
  classical
  exact ((Icc 1 a).filter (fun n => test t c n ≠ 0)).sup id

noncomputable def signPeriod (R : Type*) [CommRing R] : ℕ := by
  classical
  exact if (-1 : R) = 1 then 1 else 2

theorem test_vanish (ht : 0 < t) (ha : c^a = 0) (h : a ≤ n) :
    test t c n = 0 := by
  unfold test
  split
  · rename_i he
    have hx : c^1 = 0 := pow_eq_zero_of_le (by omega) ha
    rw [pow_one] at hx
    rw [hx, mul_zero]
  split
  · exact pow_eq_zero_of_le (by omega) ha
  · exact pow_eq_zero_of_le (le_min (h.trans (Nat.le_mul_of_pos_left _ ht)) (by omega)) ha

theorem nilStart_spec (ht : 0 < t) (ha : c^a = 0) :
    nilStart t a c ≤ m ↔ ∀ n, m < n → test t c n = 0 := by
  classical
  unfold nilStart
  rw [Finset.sup_le_iff]
  simp only [id_eq, mem_filter, mem_Icc]
  constructor
  · intro bound n hn
    by_cases h : a ≤ n
    · exact test_vanish ht ha h
    · by_contra bad
      exact hn.not_ge (bound n ⟨⟨by omega,by omega⟩,bad⟩)
  · intro vanish n h
    exact le_of_not_gt (fun hm => h.2 (vanish n hm))

def alternating (b c : R) (m : ℕ) : Prop :=
  ∀ n, m < n → row b c (n+1) + row b c n = 0

theorem pull_back (late : repeats b c m e) (he : 0 < e)
    (tail : alternating b c a) : alternating b c m := by
  have shift (n : ℕ) (hn : m < n) (k : ℕ) : row b c (n+k*e) = row b c n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, late _ (by omega), ih]
  intro n hn
  have big := Nat.le_mul_of_pos_right a he
  have h := tail (n+a*e) (by omega)
  rw [Nat.add_right_comm, shift (n+1) (by omega), shift n hn] at h
  exact h

theorem alternating_pow (alt : alternating b c m) (hn : m < n) (e : ℕ) :
    row b c (n+e) = (-1:R)^e * row b c n := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [← Nat.add_assoc, eq_neg_of_add_eq_zero_left (alt _ (by omega)), ih, pow_succ]
    ring

theorem signPeriod_dvd (R : Type*) [CommRing R] (e : ℕ) :
    signPeriod R ∣ e ↔ (-1 : R)^e = 1 := by
  classical
  unfold signPeriod
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [neg_one_pow_eq_one_iff_even h, even_iff_two_dvd]

variable [IsLocalRing R]

theorem nil_iff (ht : 0 < t) (hn : ¬ IsUnit c) (ha : c^a = 0) (he : 0 < e) :
    repeats (c^t) c m e ↔ nilStart t a c ≤ m ∧ signPeriod R ∣ e := by
  have alt_iff : nilStart t a c ≤ m ↔ alternating (c^t) c m := by
    rw [nilStart_spec ht ha]
    exact forall_congr' fun n => forall_congr' fun h =>
      (defect_iff ht hn (show 0 < n by omega)).symm
  rw [alt_iff, signPeriod_dvd]
  constructor
  · intro late
    have tail : alternating (c^t) c a :=
      fun n h => (defect_iff ht hn (by omega : 0 < n)).mpr (test_vanish ht ha h.le)
    have alt := pull_back late he tail
    refine ⟨alt, (row_unit ht hn (show 0 < m+1 by omega)).mul_right_cancel ?_⟩
    rw [← alternating_pow alt (by omega), late _ (by omega), one_mul]
  · rintro ⟨alt,hs⟩ n h
    rw [alternating_pow alt h, hs, one_mul]

end BalaPilot
