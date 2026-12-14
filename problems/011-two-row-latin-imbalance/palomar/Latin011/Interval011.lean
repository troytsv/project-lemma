module

public import Latin011.Pad
public import Latin011.Upper
public import Latin011.Problem011

@[expose] public section

open LatinRectangle
namespace LatinTail

private theorem upper_polynomial_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (256/2187:ℚ)*a^3 + 2*a^2 ≤ (256/2187:ℚ)*b^3 + 2*b^2 := by
  gcongr

private theorem enlarged_upper {b r : ℕ} (L : Rectangle 2 b)
    (hL : imbalance L ≤ (256/2187:ℚ)*(b:ℚ)^3 + 2*(b:ℚ)^2)
    (hr : 2 ≤ r) (hr19 : r ≤ 19) :
    ∃ P : Rectangle 2 (b+r), imbalance P ≤
      (256/2187:ℚ)*((b+r : ℕ):ℚ)^3 + 53*((b+r : ℕ):ℚ)^2 := by
  obtain ⟨P,hP⟩ := exists_padding (n:=b) (r:=r) L hr hr19
  have hcast : (b:ℚ) ≤ ((b+r:ℕ):ℚ) := by
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hmono := upper_polynomial_mono (Nat.cast_nonneg b) hcast
  exact ⟨P, by linarith only [hL,hP,hmono]⟩

theorem upper_with_padding (n : ℕ) (hn : 20 ≤ n) :
    ∃ L : Rectangle 2 n, imbalance L ≤ (256/2187:ℚ)*(n:ℚ)^3 + 53*(n:ℚ)^2 := by
  let m := (n-2)/18
  let b := 9*(2*m)
  let r := n-b
  have hm : 0 < m := by dsimp [m]; omega
  have hr : 2 ≤ r := by dsimp [r,b,m]; omega
  have hr19 : r ≤ 19 := by dsimp [r,b,m]; omega
  have hn' : b+r = n := by dsimp [r,b,m]; omega
  obtain ⟨L,hL⟩ := construction_bound m hm
  have hcast : (b:ℚ) = 9*(2*(m:ℚ)) := by dsimp [b]; push_cast; rfl
  have hL' : imbalance L ≤ (256/2187:ℚ)*(b:ℚ)^3 + 2*(b:ℚ)^2 := by
    rw [hcast]
    exact hL
  have h := enlarged_upper (b:=b) (r:=r) L hL' hr hr19
  exact hn' ▸ h

/-- Both bounds hold at every sufficiently large size, for the physical two-row objective. -/
theorem two_row_interval_eventual (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ L : Rectangle 2 n, (29/324 - ε)*(n:ℚ)^3 ≤ imbalance L) ∧
      (∃ L : Rectangle 2 n, imbalance L ≤ (256/2187 + ε)*(n:ℚ)^3) := by
  obtain ⟨N₀, lower⟩ := two_row_eventual ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (53/ε)
  refine ⟨max N₀ (max 20 q), fun n hn => ⟨lower n (le_trans (le_max_left _ _) hn),?_⟩⟩
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hqn : q ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨L,hL⟩ := upper_with_padding n hn20
  have hqn' : (q:ℚ) ≤ n := by exact_mod_cast hqn
  have hf : 53 ≤ (n:ℚ)*ε := ((div_lt_iff₀ hε).mp (hq.trans_le hqn')).le
  have hcost := mul_le_mul_of_nonneg_right hf (sq_nonneg (n:ℚ))
  exact ⟨L, hL.trans (by nlinarith only [hcost])⟩

end LatinTail
