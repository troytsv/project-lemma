module

public import Lemma030.Six

@[expose] public section

/-! Uniform reflection growth, with no prime cutoff. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

theorem growth (h : Free B) (hn : 5 ≤ B.card) : 2*B.card ≤ (off B).card := by
  have hp := p_card B
  have h2 := double_prime (p := p) (by omega)
  have h3 := triple_prime (p := p) (by omega)
  by_cases h5 : B.card = 5
  · have := five h h2 h3 h5
    omega
  by_cases h6 : B.card = 6
  · have := six h h6
    omega
  by_cases h7 : B.card = 7
  · have := seven_strict h h2 h3 h7
    omega
  by_cases h8 : B.card = 8
  · have := eight h h2 h3 h8
    omega
  have h9 : 9 ≤ B.card := by omega
  have hq := quantitative h h2 h3
  have ht := mass_add B
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B.card+3 by omega)
  nlinarith

theorem all_primes (h : Free B) (hn : 5 ≤ B.card) : 3*B.card ≤ (values B).card := by
  have := growth h hn
  have := split_card B
  omega

theorem prime_quantitative (h : Free B) (hn : 4 ≤ B.card) :
    3 * (B.card*(B.card-1)) ≤ (B.card+3)*(off B).card := by
  have hp := p_card B
  exact quantitative h (double_prime (by omega)) (triple_prime (by omega))

end Reflection
