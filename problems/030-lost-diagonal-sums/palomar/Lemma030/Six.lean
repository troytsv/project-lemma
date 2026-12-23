module

public import Lemma030.Congruence
public import Lemma030.PrimeStep

@[expose] public section

/-!
At six points, a putative failure forces the directions of odd
multiplicity to form a doubling-invariant set of cardinality six.
-/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

private def u (x : ℕ) := 2*x - x%2

private lemma local_six : ∀ x y : Fin 4, x.val+y.val ≤ 4 →
    2*(x.val*y.val) ≤ u x + u y ∧
      (2*(x.val*y.val) = u x + u y → x.val%2 = y.val%2) := by decide

theorem six (h : Free B) (hn : B.card = 6) : 12 ≤ (off B).card := by
  have hp : 6 ≤ p := hn ▸ p_card B
  have h2 := double_prime (p := p) (by omega)
  have h3 := triple_prime (p := p) (by omega)
  have hx : X B ≤ B.card*11 := pack_bound h (K := 4) (by omega) (by omega)
  have hm : mass B = 30 := by rw [mass,hn]
  have hd := discrete h 2
  have he := (second_comparison h2 B).1
  obtain ⟨q,hq⟩ := mod_eight h
  by_contra! hc
  have hr : ∀ d ∈ D B, r B d ≤ 3 := by
    intro d hd
    have := half h (mem_D.mp hd).1
    omega
  have hw : ∀ d ∈ D B, 2*(r B d*r B (d+d)) ≤ u (r B d) + u (r B (d+d)) ∧
      (2*(r B d*r B (d+d)) = u (r B d) + u (r B (d+d)) → r B d%2 = r B (d+d)%2) := by
    intro d hd
    have hz := (mem_D.mp hd).1
    have hh := chain h hz (h2.nonzero hz)
    have := half h (h3.nonzero hz)
    have := half h (h2.nonzero hz)
    have := hr d hd
    exact local_six ⟨r B d,by omega⟩ ⟨r B (d+d),by omega⟩ (by dsimp only; omega)
  let S := {d ∈ D B | r B d % 2 = 1}
  let H := {d ∈ D B | r B d = 3}
  have hi : ∀ d ∈ D B, u (r B d) + (if r B d % 2 = 1 then 1 else 0) = 2*r B d ∧
      r B d^2 = u (r B d) + 4*(if r B d = 3 then 1 else 0) := by
    intro d hd
    have := hr d hd
    interval_cases r B d <;> exact ⟨rfl,rfl⟩
  have hS := sum_congr (s₁ := D B) rfl (fun d hd => (hi d hd).1)
  rw [sum_add_distrib, ← card_filter, ← mul_sum, r_mass] at hS
  change ∑ d ∈ D B, u (r B d) + S.card = 2*mass B at hS
  have hH := sum_congr (s₁ := D B) rfl (fun d hd => (hi d hd).2)
  rw [sum_add_distrib, ← mul_sum, ← card_filter] at hH
  change X B = ∑ d ∈ D B, u (r B d) + 4*H.card at hH
  have hpair := paired (fun d => -d) neg_neg H (by
    intro d hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    have h' := (r_neg B d).trans hx
    exact mem_filter.mpr ⟨mem_D.mpr ⟨neg_ne_zero.mpr (mem_D.mp hd).1,by omega⟩,h'⟩)
    (by
      intro d hd hn
      exact h2.nonzero (mem_D.mp (mem_filter.mp hd).1).1 ((neg_eq_iff_add_eq_zero.mp hn)))
  obtain ⟨m,hpair⟩ := hpair
  have hv := change_scale B u rfl (fun d => d+d) h2 (zero_add _)
  have hs := sum_le_sum (fun d hd => (hw d hd).1)
  rw [← mul_sum, sum_add_distrib] at hs
  change 2*E B ≤ _ at hs
  have hsc : S.card = 6 := by omega
  have heq : ∑ d ∈ D B, 2*(r B d*r B (d+d)) =
      ∑ d ∈ D B, (u (r B d) + u (r B (d+d))) := by
    rw [← mul_sum, sum_add_distrib]
    change 2*E B = _
    omega
  have hstab : ∀ d ∈ S, 2*d ∈ S := by
    intro d hd
    obtain ⟨hd,hu⟩ := mem_filter.mp hd
    have hd' := (sum_eq_sum_iff_of_le (fun t ht => (hw t ht).1)).mp heq d hd
    have h1 := ((hw d hd).2 hd').symm.trans hu
    rw [two_mul]
    exact mem_filter.mpr ⟨mem_D.mpr ⟨h2.nonzero (mem_D.mp hd).1,by omega⟩, h1⟩
  have hprod := stable_product S 2 (by decide) (by omega)
    (fun _ hd => (mem_D.mp (mem_filter.mp hd).1).1) (by simpa using hstab)
  rw [hsc] at hprod
  have hprime := Fact.out (p := p.Prime)
  have hcases : p ∣ 9 ∨ p ∣ 7 := hprime.dvd_mul.mp (show p ∣ 9*7 from hprod)
  have hcard := sum_le_card_nsmul (D B) (r B) 3 hr
  rw [r_mass, smul_eq_mul] at hcard
  have := p_card (D B)
  rcases hcases with h9|h7
  · have := Nat.le_of_dvd (by decide) h9
    omega
  · have := Nat.le_of_dvd (by decide) h7
    omega

end Reflection
