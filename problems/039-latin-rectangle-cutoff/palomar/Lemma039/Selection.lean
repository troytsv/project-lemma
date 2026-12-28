module

public import Lemma039.ClassWindow
public import Lemma039.PrimeWidths

@[expose] public section

open LatinPhase LatinRectangle
noncomputable section
namespace LatinSelect

/-- The order of choice is m,C, then a prime threshold P. The same
    m,C work for all primes past P. The auxiliary lower bound M on
    m need not depend on the requested physical width. -/
theorem fixed_selection (h : Estimate14) {a ε : ℝ} (ha : 1/2 ≤ a)
    (ha₀ : a ≤ cutoff) (he : 0 < ε) (M : ℕ) :
    ∃ m C : ℕ, 2 ≤ m ∧ M ≤ m ∧ C = ⌊(B m:ℝ)/a⌋₊ + 1 ∧
      m^2 < C ∧ C ≤ 2*m^2 ∧ ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
        let k := B m * ((p-1)/2)
        let n := C * ((p-1)/2)
        5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧
        a-ε < (k:ℝ)/n ∧ (k:ℝ)/n < a ∧
        ∃ L : Rectangle k n, score L < 5/(3*a)*(cutoff-a) + ε := by
  obtain ⟨m,C,hm,hM,heq,hr,h2,hl,hu,hprice⟩ := choose_classes ha ha₀ he M
  obtain ⟨P,hP⟩ := copy_width h hm hr.le h2 (half_pos he)
  refine ⟨m,C,hm,hM,heq,hr,h2,P,?_⟩
  intro p hp hpr
  obtain ⟨hp5,hk,hn,ht,hR,L,hL⟩ := hP p hp hpr
  exact ⟨hp5,hk,hn,ht,hl.trans_eq hR.symm,hR.trans_lt hu,L,by linarith only [hL,hprice]⟩

/-- Now take a prime large enough to enforce both physical dimensions.
The normalized cost is the actual Latin score, with no infimum left. -/
theorem cofinal (h : Estimate14) {a ε : ℝ} (ha : 1/2 ≤ a)
    (ha₀ : a ≤ cutoff) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧
      a-ε < (k:ℝ)/n ∧ (k:ℝ)/n < a ∧
      ∃ L : Rectangle k n, score L < 5/(3*a)*(cutoff-a) + ε := by
  obtain ⟨m,C,_,_,_,_,_,P,hP⟩ := fixed_selection h ha ha₀ he N
  obtain ⟨p,hp,hpr,_,hN⟩ := late_prime P N
  obtain ⟨_,hk,hn,ht,hrest⟩ := hP p hp hpr
  exact ⟨C * ((p-1)/2),B m * ((p-1)/2),hN.trans ht,hk,hn,hrest⟩

theorem endpoint (h : Estimate14) (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧
      cutoff-ε < (k:ℝ)/n ∧ (k:ℝ)/n < cutoff ∧
      ∃ L : Rectangle k n, score L < ε := by
  have ha : 1/2 ≤ cutoff := cutoff_between.1.le
  simpa only [sub_self,mul_zero,zero_add] using cofinal h ha le_rfl he N

/-- The cutoff rules out a single positive lower constant over the
    indicated interval of heights, even if finitely many widths are ignored. -/
theorem no_uniform (h : Estimate14) {a : ℝ} (ha : cutoff ≤ a) :
    ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ 2 ≤ k ∧ k < n ∧
      (k:ℝ) < a*n ∧ ∃ L : Rectangle k n, (imbalance L:ℝ) < c * (n:ℝ)^3 := by
  intro c hc N
  obtain ⟨n,k,hN,hk,hn,_,hka,L,hL⟩ := endpoint h c hc N
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n,k,hN.trans hn.le,hk,hn,(div_lt_iff₀ hn').mp (hka.trans_le ha),L,
    (div_lt_iff₀ (pow_pos hn' 3)).mp hL⟩

end LatinSelect
end
