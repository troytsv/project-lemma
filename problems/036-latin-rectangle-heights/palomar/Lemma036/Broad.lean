module

public import Lemma036.Joint
public import Lemma036.Trivial
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

open Finset
namespace LatinGrid
variable {n k q s : ℕ}

theorem scale_choice (hn : 0 < n) : ∃ s : ℕ, 0 < s ∧ n ≤ s^2 ∧ s^2 ≤ 4*n := by
  have h := Nat.sqrt_pos.mpr hn
  refine ⟨n.sqrt+1,by omega,(Nat.lt_succ_sqrt' n).le,?_⟩
  calc
    _ ≤ (2*n.sqrt)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*n.sqrt^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

theorem width_square (q : ℕ) (hs : s^2 ≤ 4*n) :
    (width q s:ℚ)^2 ≤ 2^38*(q:ℚ)^4*n := by
  have h : (s:ℚ)^2 ≤ 4*n := by exact_mod_cast hs
  rw [width_cast]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (q:ℚ)^4 by positivity)]

theorem large_price (hq : 2 ≤ q) (hs : s^2 ≤ 4*n) :
    76*(n:ℚ)^3 + 166*(n:ℚ)^2*(width q s:ℚ)^2 ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3 := by
  have hq' : (1:ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hq')
    (show 0 ≤ (n:ℚ)^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (width_square q hs) (sq_nonneg (n:ℚ))
  linarith only [h₁,h₂,show 0 ≤ (n:ℚ)^3 by positivity]

theorem small_price (hs : s^2 ≤ 4*n) (hb : n < 4*width q s) :
    (n:ℚ)^4 ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3 := by
  have h : (n:ℚ) ≤ 4*(width q s:ℚ) := by exact_mod_cast hb.le
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg (n:ℚ))
  have h₂ := mul_le_mul_of_nonneg_left (width_square q hs) (sq_nonneg (n:ℚ))
  linarith only [h₁,h₂,show 0 ≤ (q:ℚ)^4*n^3 by positivity]

/-- Uniform Li–Ganesh imbalance upper bound for genuine Latin rectangles.
All parameters are variable. The condition includes q = 2 and n = 2k+1. -/
theorem broad_centers (k n q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q)
    (h : q*k ≤ (q-1)*(n-1)) :
    ∃ R : LatinRectangle.Rectangle k n,
      LatinRectangle.imbalance R ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3 := by
  have hkn := room_rows hq hk h
  obtain ⟨s,hs,hn,ht⟩ := scale_choice (show 0 < n by omega)
  by_cases hb : 4 * width q s ≤ n
  · obtain ⟨R,hR⟩ := large_layout hs hn hq hk h hb
    exact ⟨R,hR.trans (large_price hq ht)⟩
  · obtain ⟨R,hR⟩ := basic_bound hkn
    exact ⟨R,hR.trans (small_price ht (lt_of_not_ge hb))⟩

/-- Entry-oriented spelling. Columns are injective and distances are
between positions in each row, via its inverse. -/
theorem broad_entries (k n q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q)
    (h : q*k ≤ (q-1)*(n-1)) :
    ∃ L : Fin k → Equiv.Perm (Fin n),
      (∀ j, Function.Injective (fun i => L i j)) ∧
      (∑ x, ∑ y, if x < y then
        |(∑ i, |(((L i).symm x).val:ℚ) - ((L i).symm y).val|) -
          k*((n:ℚ)+1)/3| else 0) ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3 := by
  obtain ⟨R,hR⟩ := broad_centers k n q hk hq h
  refine ⟨fun i => (R.pos i).symm,?_,?_⟩
  · intro j i l he
    change (R.pos i).symm j = (R.pos l).symm j at he
    apply R.distinctColumns ((R.pos i).symm j)
    change (R.pos i) ((R.pos i).symm j) = (R.pos l) ((R.pos i).symm j)
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
  · exact hR

end LatinGrid
