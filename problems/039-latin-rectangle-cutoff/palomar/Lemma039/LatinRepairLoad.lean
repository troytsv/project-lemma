module

public import Lemma039.Repaint

@[expose] public section

/-! A capacity test for arbitrary raw permutation rows. The slack parameter is
independent of both the height of the rectangle and the variance scale. -/
open Finset LatinGrid

namespace LatinRepair
variable {k n q s : ℕ}

/-- Equation (12) with enough spare capacity for three disjoint intervals.
The factor of three is on the main difference, not on the additive allowance. -/
def Capacity (P : Layout k n) (q s : ℕ) : Prop :=
  ∀ (x : Fin n) (a b : ℕ), a ≤ b → b ≤ n →
    3*(q:ℚ)*window P x a b ≤
      3*((q:ℚ)-1)*((b:ℚ)-a) + 131072*(q:ℚ)^2*s

theorem of_window (P : Layout k n) {ρ E : ℚ}
    (h : ∀ (x : Fin n) (a b : ℕ), a ≤ b → b ≤ n →
      window P x a b ≤ ρ*((b:ℚ)-a) + E)
    (hd : (q:ℚ)*ρ ≤ q-1) (he : 3*E ≤ 131072*(q:ℚ)*s) :
    Capacity P q s := by
  intro x a b hab hn
  have hp : 0 ≤ (b:ℚ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  linarith only [mul_le_mul_of_nonneg_left (h x a b hab hn) (Nat.cast_nonneg (α:=ℚ) q),
    mul_le_mul_of_nonneg_right hd hp, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) q)]

/-- The full interval supplies the room required by the colouring. -/
theorem height (P : Layout k n) (hc : Capacity P q s) (hq : 2 ≤ q)
    (hs : 0 < s) (hw : 4 * width q s ≤ n) : k < n := by
  have hp := width_pos hq hs
  have hn : 0 < n := by omega
  let x : Fin n := ⟨0,hn⟩
  have all : window P x 0 n = k := by
    simp [window, Fin.is_lt]
  have h := hc x 0 n (by omega) le_rfl
  rw [all,Nat.cast_zero,sub_zero] at h
  have hw' : 4*(width q s:ℚ) ≤ n := by exact_mod_cast hw
  rw [width_cast] at hw'
  by_contra! hk
  have hu := mul_le_mul_of_nonneg_left (show (n:ℚ) ≤ k by exact_mod_cast hk)
    (Nat.cast_nonneg (α:=ℚ) q)
  linarith only [hu,h,hw',show 0 < (n:ℚ) by exact_mod_cast hn]

variable (g : Strip n (width q s))

/-- A common threshold describes the three source intervals. Only the mean
uses this fact. The actual thresholds on different rows are independent. -/
theorem fixed_load (P : Layout k n) (hc : Capacity P q s) (hq : 2 ≤ q)
    (d : g.Idx) (x : Fin n) (u : Coin (width q s)) :
    (∑ i, if g.land u (P i x) = d then (1:ℚ) else 0) + 131072 * q * (s:ℚ) ≤ g.len d := by
  have h := g.safe d u
  have hb := g.bounds d
  have hl := hc x _ _ (Nat.sub_le (g.lo d) (g.flap d.val u)) (by omega)
  have hm := hc x _ _ h.2.1 (by omega)
  have hr := hc x _ _ (Nat.le_add_right _ _) h.2.2
  have hw : (width q s:ℚ) ≤ g.len d := by exact_mod_cast (g.lengths d).1
  rw [width_cast] at hw
  have hq' : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  apply (mul_le_mul_iff_right₀ hq').mp
  simp only [Strip.pieces, sum_add_distrib]
  unfold window at hl hm hr
  linarith only [hl,hm,hr,hw,g.lengths_add d u,
    congrArg (fun t : ℚ => q*t) (g.lengths_add d u)]

theorem mean_load (P : Layout k n) (hc : Capacity P q s) (hq : 2 ≤ q)
    (d : g.Idx) (x : Fin n) :
    (∑ i, avg (fun u => (g.markBit P d x i u:ℚ))) + 131072 * q * (s:ℚ) ≤ g.len d := by
  have : NeZero (2 * width q s) := ⟨ne_of_gt (Nat.mul_pos (by decide) g.pos)⟩
  rw [← ave_sum univ (fun u i => (g.markBit P d x i u:ℚ)), ← le_sub_iff_add_le]
  apply ave_le
  intro u
  rw [le_sub_iff_add_le]
  simpa only [Strip.markBit,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    fixed_load g P hc hq d x u

theorem one_test (P : Layout k n) (hc : Capacity P q s) (hq : 2 ≤ q) (hs : 0 < s)
    (d : g.Idx) (x : Fin n) :
    odds (fun ω : Fin k → Coin (width q s) => g.len d <
      (univ.filter (fun i => g.land (ω i) (P i x) = d)).card) ≤ costBit s := by
  have : NeZero (2 * width q s) := ⟨ne_of_gt (Nat.mul_pos (by decide) g.pos)⟩
  have h := overload hq hs (g.lengths d).2 (g.markBit P d x) (g.mark_bound P d x)
    (mean_load g P hc hq d x)
  simpa only [ntotal,Strip.markBit,card_filter] using h

theorem risk (P : Layout k n) (hc : Capacity P q s) (hq : 2 ≤ q) (hs : 0 < s) :
    odds (g.overflow P) ≤ (n:ℚ)*n*costBit s := by
  let H (x : Fin n) (d : g.Idx) (ω : Fin k → Coin (width q s)) :=
    g.len d < (univ.filter (fun i => g.land (ω i) (P i x) = d)).card
  have hu := odds_any (fun x ω => ∃ d, H x d ω)
    (fun x => odds_any (H x) (fun d => one_test g P hc hq hs d x))
  rw [Fintype.card_fin,show Fintype.card g.Idx = g.last+1 from Fintype.card_fin _] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.count) (bit_pos s).le) (by positivity))

/-- The union estimate permits a logarithmic width parameter. -/
theorem risk_budget (hs : 0 < s) (hn : n ≤ 2^(6*s-1)) :
    (n:ℚ)*n*costBit s ≤ 1/4 := by
  have hm : (n:ℚ) ≤ 2^(6*s-1) := by exact_mod_cast hn
  unfold costBit
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by decide)]
  calc
    _ ≤ ((2:ℚ)^(6*s-1) * 2^(6*s-1)) * 4 := by gcongr
    _ = _ := by
      rw [show (4:ℚ) = 2^2 by norm_num,← pow_add,← pow_add,one_mul]
      congr 1
      omega

theorem power_budget (hs : 0 < s) (hn : n ≤ s^4) : n ≤ 2^(6*s-1) := by
  calc
    n ≤ s^4 := hn
    _ ≤ (2^s)^4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le _
    _ = 2^(s*4) := (pow_mul (2:ℕ) s 4).symm
    _ ≤ 2^(6*s-1) := Nat.pow_le_pow_right (by decide) (by omega)

end LatinRepair
