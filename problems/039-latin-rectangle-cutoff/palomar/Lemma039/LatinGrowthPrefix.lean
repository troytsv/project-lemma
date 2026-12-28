module

public import Lemma039.LatinGrowthAfter
public import Lemma039.LatinRepairRate

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinGrowth

def indexBound (p : ℕ) := 6*(Nat.log 2 p + 2)
def prefixPrice (p s : ℕ) : ℕ := ⌈Real.sqrt s⌉₊ * (22+indexBound p)

theorem prefix_exponent {m p k N : ℕ} (hm : 2 ≤ m) (hp : 5 ≤ p)
    (small : m^96 ≤ p) (kn : k ≤ N) (upper : N ≤ m^2*p) :
    16*k*(N+1) ≤ 2^indexBound p := by
  have po : 0 < p := by omega
  have mp : 0 < m := by omega
  have u : N ≤ p^2 := by
    rw [sq]
    exact upper.trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right mp (by decide : 2 ≤ 96)).trans small))
  have v : N+1 ≤ 2*p^2 := by have := pow_pos po 2; omega
  have decomp : indexBound p = 6 + (Nat.log 2 p+1)*6 := by unfold indexBound; omega
  calc
    _ ≤ 16*p^2*(2*p^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (kn.trans u)) v
    _ = 32*p^4 := by ring
    _ ≤ 2^6*p^6 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right po (by decide))
    _ ≤ 2^6 * (2^(Nat.log 2 p+1))^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) p).le 6)
    _ = _ := by rw [decomp,← pow_mul,← pow_add]

theorem prefix_price {p s : ℕ} (hp : 5 ≤ p) (hs : s ≤ p) :
    prefixPrice p s ≤ 12*step p := by
  have low : 2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
  have h : 22+indexBound p ≤ 12*(Nat.log 2 p+2) := by unfold indexBound; omega
  have top : ⌈Real.sqrt s⌉₊ ≤ ⌈Real.sqrt p⌉₊ :=
    Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast hs))
  exact (Nat.mul_le_mul top h).trans_eq (by unfold step; ring)

def slackAfter (m p N n : ℕ) (E : Type) [Fintype E] : ℝ :=
  slack m p E + slope m p E + 2 * scaled m p N n E * prefixPrice p (N-n)

def vPrice (p n q : ℕ) : ℝ := (LatinGrid.width q (step p):ℝ)/Real.sqrt n

def vCoeff (q : ℕ) : ℝ := (2:ℝ)^21*(q:ℝ)^2

/-- Growth conditions required for the same q at either width. -/
structure Room (a δ : ℝ) (q : ℕ) : Prop where
  q_two : 2 ≤ q
  gap : (q:ℝ)*(a+257*δ) ≤ (q:ℝ)-1
  tiny : vCoeff q * δ ≤ 1/4

theorem room_threshold {a : ℝ} {q : ℕ} (hq : 2 ≤ q) (gap : (q:ℝ)*a < q-1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, δ ≤ ε → Room a δ q := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have vc : 0 < vCoeff q := by unfold vCoeff; positivity
  have rem : 0 < (q:ℝ)-1-q*a := sub_pos.mpr gap
  refine ⟨min (((q:ℝ)-1-q*a)/(257*q)) ((1/4)/vCoeff q),
    lt_min (by positivity) (by positivity),?_⟩
  intro δ hδ
  obtain ⟨h1,h2⟩ := le_min_iff.mp hδ
  refine ⟨hq,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 257*q)).mp h1]
  · rw [mul_comm]
    exact (le_div_iff₀ vc).mp h2

theorem spare {p n q : ℕ} (np : 0 < n) (small : vPrice p n q ≤ 1/4) :
    4*LatinGrid.width q (step p) ≤ n := by
  have mn : (1:ℝ) ≤ n := by exact_mod_cast np
  have h : Real.sqrt n ≤ (n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ n),sq]
    exact le_mul_of_one_le_left (by positivity) mn
  have u := (div_le_iff₀ (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < n))).mp small
  exact_mod_cast (show (4:ℝ)*LatinGrid.width q (step p) ≤ n by linarith only [h,u])

end LatinGrowth
end
