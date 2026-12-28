module

public import Lemma039.Pieces

@[expose] public section

open Finset
namespace LatinGrid
variable {n k s q ℓ : ℕ}

theorem room_rows (hq : 2 ≤ q) (hk : 2 ≤ k) (h : q*k ≤ (q-1)*(n-1)) : k < n := by
  have hh : q*k ≤ q*(n-1) :=
    h.trans (Nat.mul_le_mul_right (n-1) (Nat.sub_le q 1))
  have := Nat.le_of_mul_le_mul_left hh (by omega)
  omega

theorem density_gap (hq : 2 ≤ q) (hk : 2 ≤ k) (h : q*k ≤ (q-1)*(n-1)) :
    (q:ℚ) * density k n ≤ q-1 := by
  have hkn := room_rows hq hk h
  have hp : 0 < (n:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have eq : ((q*k:ℕ):ℚ) ≤ (((q-1)*(n-1):ℕ):ℚ) := by exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_sub (by omega : 1≤n),
    Nat.cast_one] at eq
  rw [density,← mul_div_assoc,div_le_iff₀ hp]
  exact eq

theorem margin (hq : 2 ≤ q) (hk : 2 ≤ k) (h : q*k ≤ (q-1)*(n-1)) (hℓ : width q s ≤ ℓ) :
    density k n * ℓ + 3900*s + 131072*q*(s:ℚ) ≤ ℓ := by
  have hd := mul_le_mul_of_nonneg_right (density_gap hq hk h) (Nat.cast_nonneg (α:=ℚ) ℓ)
  have hw : (width q s : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  rw [width_cast] at hw
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℚ) := by linarith only [hq']
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hd,hw,mul_le_mul_of_nonneg_right hq' (show 0 ≤ (q:ℚ)*s by positivity),
    show 0 ≤ (q:ℚ)*s by positivity]

namespace Strip
variable (g : Strip n (width q s))

def markBit (P : Layout k n) (d : g.Idx) (x : Fin n) (i : Fin k) (u : Coin (width q s)) : ℕ :=
  if g.land u (P i x) = d then 1 else 0

theorem mark_bound (P : Layout k n) (d : g.Idx) (x : Fin n) (i : Fin k) (u : Coin (width q s)) :
    g.markBit P d x i u ≤ 1 := by unfold markBit; split <;> omega

theorem average_load (P : Layout k n) (sp : Sparse s P) (d : g.Idx) (x : Fin n)
    (hq : 2 ≤ q) (hk : 2 ≤ k) (h : q*k ≤ (q-1)*(n-1)) :
    (∑ i, avg (fun u => (g.markBit P d x i u:ℚ))) + 131072 * q * (s:ℚ) ≤ g.len d := by
  have : NeZero (2 * width q s) := ⟨ne_of_gt (Nat.mul_pos (by decide) g.pos)⟩
  apply le_trans _ (margin hq hk h (g.lengths d).1)
  apply add_le_add_left
  rw [← ave_sum univ (fun u i => (g.markBit P d x i u:ℚ))]
  apply ave_le
  intro u
  simpa only [markBit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using g.assign_window d u P sp x

end Strip
end LatinGrid
