module

public import Bala021.Rows
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace BalaPilot
variable {R : Type*} [CommRing R] {b c : R} {e m : ℕ}

def repeats (b c : R) (m e : ℕ) : Prop :=
  ∀ n : ℕ, m < n → row b c (n + e) = row b c n

theorem reset (hx : b^e = 1) (hy : weight b c e = 1) : repeats b c 0 e := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      rw [Nat.succ_add, Nat.zero_add, step, hx, hy]
      simp [row, weight]
    | succ n ih =>
      rw [Nat.succ_add, step, step, ih, wshift, pow_add, hx, hy]
      simp

theorem translate {P : ℕ} (hp : 0 < P) (pure : repeats b c 0 P)
    (late : repeats b c m e) : repeats b c 0 e := by
  have shift (n : ℕ) (hn : 0 < n) (k : ℕ) : row b c (n+k*P) = row b c n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, pure _ (by omega), ih]
  intro n hn
  have big := Nat.le_mul_of_pos_right m hp
  have h := late (n+m*P) (by omega)
  rw [Nat.add_right_comm, shift (n+e) (by omega), shift n hn] at h
  exact h

noncomputable def ordinary (b c : R) : ℕ := orderOf b * orderOf (weight b c (orderOf b))

theorem weightMultiple (b c : R) (k : ℕ) :
    weight b c (orderOf b * k) = weight b c (orderOf b)^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [Nat.mul_succ, wshift, ih, pow_orderOf_eq_one, one_pow, mul_one, pow_succ]

variable [Finite R]

theorem unit_order_pos (hb : IsUnit b) : 0 < orderOf b := by
  let _ : Finite Rˣ := Finite.of_injective (fun u : Rˣ => (u : R)) Units.val_injective
  exact hb.isOfFinOrder.orderOf_pos

theorem ordinary_pos (hb : IsUnit b) (hc : IsUnit c) : 0 < ordinary b c :=
  Nat.mul_pos (unit_order_pos hb)
    (unit_order_pos ((hc.pow (orderOf b)).mul (hb.pow ((orderOf b).choose 2))))

omit [Finite R] in
theorem ordinary_dvd (b c : R) (e : ℕ) :
    ordinary b c ∣ e ↔ b^e = 1 ∧ weight b c e = 1 := by
  unfold ordinary
  constructor
  · rintro ⟨k,rfl⟩
    rw [Nat.mul_assoc, weightMultiple, pow_mul b, pow_orderOf_eq_one, one_pow,
      pow_mul, pow_orderOf_eq_one, one_pow]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨k,rfl⟩ := orderOf_dvd_iff_pow_eq_one.mpr hx
    rw [weightMultiple] at hy
    exact Nat.mul_dvd_mul_left _ (orderOf_dvd_iff_pow_eq_one.mpr hy)

theorem pure_of_late (hb : IsUnit b) (hc : IsUnit c) (late : repeats b c m e) :
    repeats b c 0 e := by
  have h := (ordinary_dvd b c (ordinary b c)).mp dvd_rfl
  exact translate (ordinary_pos hb hc) (reset h.1 h.2) late

theorem late_obstruction [IsLocalRing R] (hb : IsUnit b) (hc : IsUnit c)
    (late : repeats b c m e) :
    (b^e = 1 ∧ weight b c e = 1) ∨
    (b^e = -1 ∧ b = -1 ∧ c^2 - 2*c + 2 = 0 ∧ c*(1+weight b c e) = 2) :=
  five hb hc e (fun n hn _ => pure_of_late hb hc late n hn)

end BalaPilot
