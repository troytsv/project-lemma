module

public import Lemma039.LatinGrowthPair
public import Lemma039.LatinGrowthRatio

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinGrowth

def half (p : ℕ) := (p-1)/2
def height (m p : ℕ) := B m * half p
def full (C p : ℕ) := C * half p
def forFloor (k : ℕ) (a : ℝ) := ⌈(k:ℝ)/a⌉₊
def forCeil (k : ℕ) (a : ℝ) := ⌊(k:ℝ)/a⌋₊

/-- The same old height and width cover the two different new widths.
    This asserts arithmetic feasibility, not a deletion theorem. -/
structure Sizes (a : ℝ) (m p k N : ℕ) : Prop where
  k_pos : 0 < k
  old : N ≤ m^2*p
  high : m^2*p ≤ 8*k
  le : k ≤ forCeil k a
  order : forCeil k a ≤ forFloor k a
  gap : forFloor k a ≤ forCeil k a+1
  full_le : forFloor k a ≤ N
  drop : N ≤ forCeil k a + half p
  floor_ok : ⌊a*(forFloor k a:ℝ)⌋₊ = k
  ceil_ok : ⌈a*(forCeil k a:ℝ)⌉₊ = k
  control : ∀ n : ℕ, forCeil k a ≤ n → n ≤ forFloor k a →
    2*(N-n) ≤ N ∧ |(k:ℝ)-a*n| < 1 ∧ (N:ℝ)/n ≤ 1+2/(m:ℝ)^2

theorem wide_columns {m p : ℕ} (hm : 2 ≤ m) (hp : 5 ≤ p)
    (hb : 1/2 < ratio m) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) :
    Sizes a m p (height m p) (full (classes m a) p) := by
  let C := classes m a
  let k := height m p
  let N := full C p
  let r := half p
  have mp : 0 < m := by omega
  have hr : 0 < r := by unfold r half; omega
  have r4 : p ≤ 4*r := by unfold r half; omega
  have r2 : 2*r ≤ p := by unfold r half; omega
  have b : m^2 ≤ 2*B m := by
    have b' := (lt_div_iff₀ (by positivity : 0 < (m:ℝ)^2)).mp hb
    exact_mod_cast (show (m:ℝ)^2 ≤ 2 * (B m:ℝ) by linarith only [b'])
  have bp := B_pos mp
  have kp : 0 < k := Nat.mul_pos bp hr
  have rr : r ≤ k := by
    simpa only [one_mul,k,height,r] using Nat.mul_le_mul_right r (show 1 ≤ B m from bp)
  have big : m^2*p ≤ 8*k := (Nat.mul_le_mul b r4).trans_eq (by unfold k height r; ring)
  obtain ⟨_,cu,_⟩ := classes_bounds m hm ha ha'
  have small : N ≤ m^2*p := by
    calc
      _ ≤ (2*m^2)*r := Nat.mul_le_mul_right r cu
      _ = m^2*(2*r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ r2
  obtain ⟨le,o,g,f,d,fl,ce⟩ := pair (B m) r ha ha'
  refine ⟨kp,small,big,le,o,g,f,d,fl,ce,?_⟩
  intro n hn hu
  have kn : k ≤ n := le.trans hn
  have ns : N ≤ n+r := d.trans (Nat.add_le_add_right hn r)
  have nr : r ≤ n := rr.trans kn
  have np : 0 < (n:ℝ) := by exact_mod_cast kp.trans_le kn
  have bound : m^2 * N ≤ m^2*n + 2*n := by
    calc
      _ ≤ m^2*(n+r) := Nat.mul_le_mul_left _ ns
      _ = m^2*n + m^2*r := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add_left
        ((Nat.mul_le_mul_right r b).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 kn)) _
  refine ⟨by change 2*(N-n) ≤ N; omega,pair_error k n ha ha' hn hu,?_⟩
  have v : (m:ℝ)^2 * N ≤ (m:ℝ)^2*n+2*n := by exact_mod_cast bound
  change (N:ℝ)/n ≤ _
  field_simp
  linarith only [v]

end LatinGrowth
end
