module

public import Lemma036.LimitFinite
public import Lemma036.EntryCubic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open LatinGrid LatinRectangle Real
noncomputable section
namespace LatinLimit
variable {k n N : ℕ}

def scaled (P : Layout k n) : ℝ := (raw P:ℝ)/(n:ℝ)^3

def value (k n : ℕ) : ℝ := sInf (Set.range (fun R : Rectangle k n => scaled R.pos))

def error (k n : ℕ) : ℝ := k/(2*√(n:ℝ)) + k*(2*(k:ℝ)+2)/n

theorem scaled_mono {B R : Rectangle k n} (h : imbalance B ≤ imbalance R) :
    scaled B.pos ≤ scaled R.pos := by
  change (imbalance B:ℝ)/(n:ℝ)^3 ≤ (imbalance R:ℝ)/(n:ℝ)^3
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem minimizer (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ B : Rectangle k n, (∀ R : Rectangle k n, imbalance B ≤ imbalance R) ∧
      scaled B.pos = value k n := by
  obtain ⟨R,_⟩ := latinize hk hkn (fun _ => Equiv.refl _)
  obtain ⟨B,hB,_⟩ := LatinFloor.best_rectangle R
  refine ⟨B,hB,?_⟩
  have hl : IsLeast (Set.range (fun S : Rectangle k n => scaled S.pos)) (scaled B.pos) := by
    refine ⟨⟨B,rfl⟩,?_⟩
    rintro _ ⟨S,rfl⟩
    exact scaled_mono (hB S)
  exact hl.csInf_eq.symm

theorem width_round (k : ℕ) (hn : 0 < n) :
    k*(((n.sqrt+1:ℕ):ℝ)+4*k+3)/(2*n) ≤ error k n := by
  have hr : (n.sqrt:ℝ) ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn₀
  calc
    _ ≤ k*(√(n:ℝ)+1+4*k+3)/(2*n) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)) (by positivity)
    _ = _ := by
      unfold error
      field_simp
      nlinarith only [congrArg (fun x : ℝ => (k:ℝ)*x) (Real.sq_sqrt hn₀.le)]

/-- Finite comparison. No column hypothesis on the parent, even for N < k. -/
theorem against_layout (hk : 2 ≤ k) (hkn : k ≤ n) (hN : 0 < N) (P : Layout k N) :
    value k n ≤ scaled P + k/(N:ℝ) + error k n := by
  obtain ⟨R,hR⟩ := finite_rational hk hkn hN P (Nat.succ_pos _) (Nat.lt_succ_sqrt' n).le
  obtain ⟨B,hB,he⟩ := minimizer hk hkn
  have h : scaled R.pos ≤ scaled P +
      k*(((n.sqrt+1:ℕ):ℝ)+4*k+3)/(2*n) + k/(N:ℝ) := by
    unfold scaled
    change raw R.pos/(n:ℚ)^3 ≤ _ at hR
    have r := (Rat.cast_le (K := ℝ)).mpr hR
    push_cast at r ⊢
    exact r
  rw [← he]
  refine (scaled_mono (hB R)).trans (h.trans ?_)
  linarith only [width_round k (show 0 < n by omega)]

theorem comparison (hk : 2 ≤ k) (hkn : k ≤ n) (hkN : k ≤ N) :
    value k n ≤ value k N + k/(N:ℝ) + error k n := by
  obtain ⟨R,_,he⟩ := minimizer hk hkN
  rw [← he]
  exact against_layout hk hkn (by omega : 0 < N) R.pos

end LatinLimit
end
