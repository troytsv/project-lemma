module

public import Lemma039.Restriction

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

theorem card_factor {m v : ℕ} (hm : 0 < m)
    (hv : m = v * ∏ q ∈ m.primeFactors, q) :
    B m = v^2 * ∏ q ∈ m.primeFactors, (q^2-1) := by
  have hs : ((B m):ℝ) = ((v^2 * ∏ q ∈ m.primeFactors, (q^2-1) : ℕ):ℝ) := by
    have h0 := congrArg (fun t : ℕ => (t:ℝ)) hv
    push_cast at h0
    rw [B_product hm, h0,mul_pow,← prod_pow,mul_assoc,← prod_mul_distrib,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
    congr 1
    apply prod_congr rfl
    intro q hq
    have h1 := (Nat.prime_of_mem_primeFactors hq).pos
    have h2 : 1 ≤ q^2 := Nat.one_le_pow 2 q h1
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    rw [Nat.cast_sub h2,Nat.cast_one,Nat.cast_pow]
    field_simp
  exact_mod_cast hs

/-- The square divisibility used to match a prescribed rational ratio. -/
theorem square_divides {m u : ℕ} (hm : 0 < m) (h : u^2 ∣ m) : u ∣ B m := by
  obtain ⟨v,hv⟩ := h
  have hu : 0 < u*v := by
    have hm' : 0 < u*(u*v) := by rw [← mul_assoc, ← sq, ← hv]; exact hm
    exact Nat.pos_of_dvd_of_pos (dvd_mul_left _ u) hm'
  have hm' : m ∣ (u*v)^2 := ⟨v,by rw [hv];ring⟩
  have hs : m.primeFactors ⊆ (u*v).primeFactors := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    exact Nat.mem_primeFactors.mpr ⟨hprime,
      hprime.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm'),hu.ne'⟩
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun q => q) hs) (Nat.prod_primeFactors_dvd (u*v))
  obtain ⟨w,hw⟩ := hd
  have hprod : m = (u*w) * ∏ q ∈ m.primeFactors, q := by
    calc
      m = u*(u*v) := by rw [hv]; ring
      _ = _ := by rw [hw]; ring
  rw [card_factor hm hprod,sq,mul_assoc]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- An arithmetic input for the selector. The choice of a sufficiently
    smooth modulus from an Euler product is external to this finite step. -/
theorem choose_count {m u v : ℕ} (hm : 0 < m) (hu : 0 < u) (huv : u < v)
    (hd : u^2 ∣ m) (hsmall : B m * v < m^2 * u) :
    ∃ C : ℕ, B m < C ∧ C < m^2 ∧ B m * v = C * u := by
  obtain ⟨j,hj⟩ := square_divides hm hd
  have hp : 0 < j := Nat.pos_of_dvd_of_pos (show j ∣ B m from ⟨u,by rw [hj,mul_comm]⟩) (B_pos hm)
  have he : B m * v = v*j*u := by rw [hj]; ring
  refine ⟨v*j, ?_, ?_, he⟩
  · rw [hj]
    exact (Nat.mul_lt_mul_right hp).mpr huv
  · rw [he] at hsmall
    exact (Nat.mul_lt_mul_right hu).mp hsmall

theorem ratio_selector {m p u v : ℕ} [NeZero m] [Fact p.Prime] (hp : 5 ≤ p)
    (hu : 0 < u) (huv : u < v) (hd : u^2 ∣ m) (hsmall : B m * v < m^2 * u) :
    ∃ (S : Finset (H m)) (T : Finset (ZMod p)),
      Stable Neg.neg S ∧ Transversal T ∧ B m < S.card ∧ S.card < m^2 ∧
      0 < (rows m T).card ∧ (rows m T).card * v = (symbols (↥S) T).card * u := by
  obtain ⟨C,hb,hc,h⟩ := choose_count (NeZero.pos m) hu huv hd hsmall
  obtain ⟨S,hs,hS⟩ := phase_subset m C hc.le
  obtain ⟨T,hT⟩ := exists_transversal hp
  refine ⟨S,T,hS,hT,hs.symm ▸ hb,hs.symm ▸ hc,?_,?_⟩
  · rw [row_count]
    exact Nat.mul_pos (B_pos (NeZero.pos m)) hT.positive
  · rw [row_count, symbol_count, Fintype.card_coe, hs]
    calc
      _ = B m * v * T.card := by ring
      _ = _ := by rw [h]; ring

end LatinPhase
end
