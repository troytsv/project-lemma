module

public import Lemma039.Estimate
public import Lemma039.PiWindow

@[expose] public section

open LatinPhase LatinRectangle
noncomputable section
namespace LatinSelect

/-- The finite label count is applied *after* fixing m,C. No condition
on a residue class of the prime is necessary. -/
theorem late_prime (P N : ℕ) :
    ∃ p : ℕ, P ≤ p ∧ p.Prime ∧ 5 ≤ p ∧ N ≤ (p-1)/2 := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max P (2*N+5))
  exact ⟨p, by omega, hpr, by omega, by omega⟩

theorem half_width {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (c : ℕ) :
    c * ((p-1)/2) = c * (p-1) / 2 ∧ 2 * (c * ((p-1)/2)) = c * (p-1) := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  have h : p-1 = 2*a := by omega
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  constructor
  · rw [←mul_assoc, mul_comm c 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · ring

theorem scale_width {b C t : ℕ} (hb : 0 < b) (hC : b < C) (ht : 2 ≤ t) :
    2 ≤ b*t ∧ b*t < C*t ∧ t ≤ b*t ∧
    ((b*t:ℕ):ℝ) / ((C*t:ℕ):ℝ) = (b:ℝ)/C := by
  have ht' : 0 < t := by omega
  have h : t ≤ b*t := by simpa using (Nat.mul_le_mul_right t hb)
  refine ⟨ht.trans h, Nat.mul_lt_mul_of_pos_right hC ht', h, ?_⟩
  have hn : (t:ℝ) ≠ 0 := by exact_mod_cast ht'.ne'
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hn]

/-- Direct form of (14) for *each* chosen C, retaining the stated cost. -/
theorem copy_width (h : Estimate14) {m C : ℕ} (hm : 2 ≤ m)
    (hC : m^2 ≤ C) (h2 : C ≤ 2*m^2) {δ : ℝ} (hd : 0 < δ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let k := B m * ((p-1)/2)
      let n := C * ((p-1)/2)
      5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ (k:ℝ)/n = (B m:ℝ)/C ∧
      ∃ L : Rectangle k n, score L ≤ 5 * (B m:ℝ) * ((C-m^2:ℕ):ℝ) /
        (3 * (C:ℝ)^2) + δ := by
  obtain ⟨P,hP⟩ := estimate_equiv.mp h m hm (C-m^2) (by omega) δ hd
  rw [Nat.add_sub_of_le hC] at hP
  refine ⟨max P 5, ?_⟩
  intro p hp hpr
  have hp5 : 5 ≤ p := by omega
  obtain ⟨hk,hlt,ht,he⟩ := scale_width (B_pos (show 0 < m by omega))
    ((primitive_lt hm).trans_le hC) (show 2 ≤ (p-1)/2 by omega)
  exact ⟨hp5,hk,hlt,ht,he,hP p (by omega) hpr hp5⟩

end LatinSelect
end
