module

public import Bala021.Rows
public import Mathlib.RingTheory.ZMod.LocalRing

@[expose] public section

namespace BalaPilot
open Finset
variable {R : Type*} [CommRing R]

theorem wt (c : R) (k : ℕ) : weight c c k = c^(k*(k+1)/2) := by
  have ht : k + k.choose 2 = k*(k+1)/2 := by
    calc
      _ = (k+1).choose 2 := by rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      _ = _ := by rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [weight, ← pow_add, ht]

theorem ws (c : R) (k : ℕ) : weight (c^2) c k = c^(k^2) := by
  have hs : k + 2*k.choose 2 = k^2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
      linear_combination (norm := ring) ih
  rw [weight, ← pow_mul, ← pow_add, hs]

variable {p a : ℕ} [hp : Fact p.Prime] [NeZero a]

theorem triangular (c : ZMod (p^a)) (hc : IsUnit c) (e : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      (∑ k ∈ range (n+e), c^(k*(k+1)/2) * ∏ j ∈ Ico (k+1) (n+e), (c^j-1)) =
      (∑ k ∈ range n, c^(k*(k+1)/2) * ∏ j ∈ Ico (k+1) n, (c^j-1))) :
    c^e = 1 ∧ c^(e*(e+1)/2) = 1 := by
  have out : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → row c c (n+e) = row c c n := by
    simpa only [row, wt] using h
  rcases five hc hc e out with hgood | ⟨_, he, hp', hy⟩
  · simpa only [wt] using hgood
  subst c
  rw [wt] at hy
  have hy2 : ((-1 : ZMod (p^a))^(e*(e+1)/2))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  exfalso
  apply one_ne_zero (α := ZMod (p^a))
  linear_combination 5*hp' - 3*hy2 - 3*((-1 : ZMod (p^a))^(e*(e+1)/2)-3)*hy

theorem square (c : ZMod (p^a)) (hc : IsUnit c) (e : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      (∑ k ∈ range (n+e), c^(k^2) * ∏ j ∈ Ico (k+1) (n+e), (c^(2*j)-1)) =
      (∑ k ∈ range n, c^(k^2) * ∏ j ∈ Ico (k+1) n, (c^(2*j)-1))) :
    (c^(2*e) = 1 ∧ c^(e^2) = 1) ∨ (p^a = 5 ∧ c = 3) := by
  have out : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → row (c^2) c (n+e) = row (c^2) c n := by
    simpa only [row, ws, ← pow_mul] using h
  rcases five (hc.pow 2) hc e out with hgood | ⟨_, he, hp', _⟩
  · exact Or.inl (by simpa only [ws, ← pow_mul] using hgood)
  have hl : 2*c = 1 := by linear_combination he - hp'
  have h5 : (5 : ZMod (p^a)) = 0 := by linear_combination 4*he - (2*c+1)*hl
  have hd : p^a ∣ 5 := (ZMod.natCast_eq_zero_iff 5 _).mp (by simpa using h5)
  have hn : p^a ≠ 1 := (Nat.one_lt_pow (NeZero.ne a) hp.out.one_lt).ne'
  right
  refine ⟨((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left hn, ?_⟩
  linear_combination 3*hl - c*h5

end BalaPilot
