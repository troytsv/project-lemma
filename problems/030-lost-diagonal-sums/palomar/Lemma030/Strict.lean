module

public import Lemma030.Rigidity
public import Lemma030.Orbit
public import Lemma030.Expansion

@[expose] public section

/-!
Strictness of the correlation estimate for prime fields. There are
only three possible odd cardinalities to exclude, independent of p.
-/

namespace Reflection
open Finset

private lemma card_cases : ∀ n : Fin 34, 4 ≤ n.val → n.val+3 ∣ 36 →
    (3*(n.val-1))%2 = 0 → n.val = 9 ∨ n.val = 15 ∨ n.val = 33 := by decide

private lemma drop_factor {p a b : ℕ} (hp : p.Prime) (h : p ∣ a*b)
    (h0 : 0 < a) (ha : a < p) : p ∣ b :=
  (hp.dvd_mul.mp h).resolve_left (fun e => (not_le.mpr ha) (Nat.le_of_dvd h0 e))

private lemma no_prime {p n : ℕ} (hp : p.Prime) (hn : n = 9 ∨ n = 15 ∨ n = 33)
    (h : 3*n ≤ p) (hg : p ∣ Nat.gcd (2^(3*(n-1))-1) (3^(3*(n-1))-1)) :
    n = 33 ∧ p = 193 := by
  rcases hn with rfl|rfl|rfl
  · change p ∣ 5*(7*13) at hg
    have h7 := drop_factor hp hg (by decide) (by omega)
    have h13 := drop_factor hp h7 (by decide) (by omega)
    have := Nat.le_of_dvd (by decide) h13
    omega
  · change p ∣ 7*(7*43) at hg
    have h7 := drop_factor hp hg (by decide) (by omega)
    have h43 := drop_factor hp h7 (by decide) (by omega)
    have := Nat.le_of_dvd (by decide) h43
    omega
  · change p ∣ 5*(7*(13*(17*(97*193)))) at hg
    have h7 := drop_factor hp hg (by decide) (by omega)
    have h13 := drop_factor hp h7 (by decide) (by omega)
    have h17 := drop_factor hp h13 (by decide) (by omega)
    have h97 := drop_factor hp h17 (by decide) (by omega)
    have h193 := drop_factor hp h97 (by decide) (by omega)
    exact ⟨rfl,(Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 193)).mp h193⟩

variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

theorem strict_energy (h : Free B) (hn : 4 ≤ B.card) : 3 * E B < B.card * mass B := by
  have hp := p_card B
  have h2 := double_prime (p := p) (by omega)
  have h3 := triple_prime (p := p) (by omega)
  obtain ⟨hc,hr⟩ := rigid h h2 h3
  apply lt_of_le_of_ne hc
  intro he
  have hh := hr he
  have hu := fun d hd => (hh d hd).1
  have hd := flat_size (by omega : 0 < B.card) hu
  have hdiv := flat_divides h h2 hu
  have hmax := Nat.le_of_dvd (by decide : 0 < 36) hdiv
  obtain ⟨m,hm⟩ := paired (fun d => -d) neg_neg (D B) (by
    intro d hd
    obtain ⟨hn,hp⟩ := mem_D.mp hd
    exact mem_D.mpr ⟨neg_ne_zero.mpr hn,by rwa [r_neg]⟩)
    (fun d hd hn => h2.nonzero (mem_D.mp hd).1 (neg_eq_iff_add_eq_zero.mp hn))
  have hcases : B.card = 9 ∨ B.card = 15 ∨ B.card = 33 :=
    card_cases ⟨B.card,by omega⟩ hn hdiv (by dsimp only; omega)
  have hs := (all_primes h (by omega)).trans (p_card _)
  have hy : ∀ d ∈ D B, 2*d ∈ D B := by
    intro d ht
    rw [two_mul]
    exact mem_D.mpr ⟨h2.nonzero (mem_D.mp ht).1, by rw [(hh d ht).2.1]; exact (mem_D.mp ht).2⟩
  have hz : ∀ d ∈ D B, 3*d ∈ D B := by
    intro d ht
    rw [show (3 : ZMod p)*d = d+d+d by ring]
    exact mem_D.mpr ⟨h3.nonzero (mem_D.mp ht).1, by rw [(hh d ht).2.2]; exact (mem_D.mp ht).2⟩
  have hd0 := fun (d : ZMod p) (ht : d ∈ D B) => (mem_D.mp ht).1
  have hdiv2 := stable_product (D B) 2 (by decide) (by omega) hd0 (by simpa using hy)
  have hdiv3 := stable_product (D B) 3 (by decide) (by omega) hd0 (by simpa using hz)
  rw [hd] at hdiv2 hdiv3
  obtain ⟨h33,rfl⟩ := no_prime (Fact.out : Nat.Prime p) hcases hs (Nat.dvd_gcd hdiv2 hdiv3)
  exact impossible193 h33 (by omega) hy

theorem strict_quantitative (h : Free B) (hn : 4 ≤ B.card) :
    3*mass B < (B.card+3)*(off B).card := by
  have hp := p_card B
  have ht := quantitative h (double_prime (by omega)) (triple_prime (by omega))
  have hm : mass B > 0 := Nat.mul_pos (by omega) (by omega)
  have ho : 0 < (off B).card := by
    by_contra! hz
    rw [show (off B).card = 0 by omega, mul_zero] at ht
    omega
  have hs := Nat.mul_lt_mul_of_pos_left (strict_energy h hn) ho
  suffices 3*mass B * mass B < (B.card+3)*(off B).card * mass B from
    Nat.lt_of_mul_lt_mul_right this
  nlinarith only [cauchy h,hs]

theorem above_six (h : Free B) (hn : 7 ≤ B.card) : 2*B.card < (off B).card := by
  have hp := p_card B
  have h2 := double_prime (p := p) (by omega)
  have h3 := triple_prime (p := p) (by omega)
  by_cases h7 : B.card = 7
  · have := seven_strict h h2 h3 h7
    omega
  by_cases h8 : B.card = 8
  · have := eight h h2 h3 h8
    omega
  have h9 : 9 ≤ B.card := by omega
  have hq := strict_quantitative h (by omega)
  have ht := mass_add B
  apply Nat.lt_of_mul_lt_mul_left (a := B.card+3)
  nlinarith

end Reflection
