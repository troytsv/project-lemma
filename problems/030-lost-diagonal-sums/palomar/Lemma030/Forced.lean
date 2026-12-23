module

public import Lemma030.Sidon

@[expose] public section

/-! An output count at or below the proposed equality forces two
prescribed edge multiplicities. This reduces five and six labels to a
pair of consecutive arrows and the few unused endpoints. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

lemma double_edge (he : 0 < E B) : ∃ d ∈ D B, 0 < r B (d+d) := by
  by_contra! h
  have hz : E B = 0 := sum_eq_zero fun d hd => by rw [Nat.eq_zero_of_le_zero (h d hd),mul_zero]
  omega

private lemma all_simple (h : bad 5 16 B) (h2 : Double (ZMod p))
    (hr : ∀ d ∈ D B, r B d = 1 ∧ r B (d+d) = 1) : False := by
  have hm : mass B = 20 := by rw [mass,h.1]
  have ht := r_mass B
  have hn : (D B).Nonempty := by
    by_contra! hn
    rw [hn,sum_empty] at ht
    omega
  obtain ⟨d,hd⟩ := hn
  obtain ⟨hd0,hpos⟩ := mem_D.mp hd
  obtain ⟨a,ha,had⟩ := has_edge hpos
  obtain ⟨C,hs,h0,h1,_,hc⟩ := normalize hd0 ha had
  have he : ∀ t ∈ D C, r C t = 1 ∧ 2*t ∈ D C := by
    intro t ht
    obtain ⟨ht0,hp⟩ := mem_D.mp ht
    rw [hc] at hp
    obtain ⟨hx,hy⟩ := hr _ (mem_D.mpr ⟨mul_ne_zero ht0 hd0,hp⟩)
    rw [hc,two_mul]
    exact ⟨hx,mem_D.mpr ⟨h2.nonzero ht0,by rw [hc,add_mul,hy]; decide⟩⟩
  have hh := hs.small h
  apply sidon_excluded hh h0 h1 _ (fun d hd => (he d hd).2)
  have hw := r_mass C
  rw [sum_congr rfl (fun d hd => (he d hd).1),mass,hh.1] at hw
  simpa using hw

lemma force_five (h : bad 5 16 B) :
    ∃ C, Similar B C ∧ 0 ∈ C ∧ 1 ∈ C ∧ 3 ∈ C ∧
      (2 ≤ r C 1 ∨ 2 ≤ r C 2) := by
  have hp := p_card B
  have hn := h.1
  have h2 := double_prime (p := p) (by omega)
  have hm : mass B = 20 := by rw [mass,hn]
  have hs := split_card B
  have hb := h.2.2
  have he := discrete h.2.1 2
  by_cases hi : ∃ d ∈ D B, 3 ≤ r B d + r B (d+d)
  · obtain ⟨d,hd,hh⟩ := hi
    obtain ⟨C,hc,h0,h1,h3,hx,hy⟩ :=
      through_three h.2.1 h2 (mem_D.mp hd).1 (by omega)
    exact ⟨C,hc,h0,h1,h3,by omega⟩
  · push Not at hi
    have hw : ∀ d ∈ D B, r B d*r B (d+d) ≤ r B d := by
      intro d hd
      have := hi d hd
      have := (mem_D.mp hd).2
      simpa only [mul_one] using Nat.mul_le_mul_left (r B d) (show r B (d+d) ≤ 1 by omega)
    have hg := sum_le_sum hw
    rw [r_mass] at hg
    change E B ≤ mass B at hg
    have ht : ∑ d ∈ D B, r B d*r B (d+d) = ∑ d ∈ D B, r B d := by
      rw [r_mass]
      change E B = mass B
      omega
    exfalso
    apply all_simple h h2
    intro d hd
    have hv := (sum_eq_sum_iff_of_le hw).mp ht d hd
    have hz := (mem_D.mp hd).2
    have hy : r B (d+d) = 1 := Nat.eq_of_mul_eq_mul_left hz (by rw [hv,mul_one])
    have := hi d hd
    omega

lemma force_six (h : bad 6 19 B) :
    ∃ C, Similar B C ∧ 0 ∈ C ∧ 1 ∈ C ∧ 3 ∈ C ∧
      2 ≤ r C 1 ∧ 2 ≤ r C 2 := by
  have hp := p_card B
  have hn := h.1
  have h2 := double_prime (p := p) (by omega)
  have hm : mass B = 30 := by rw [mass,hn]
  have hs := split_card B
  have hb := h.2.2
  have he := discrete h.2.1 2
  by_cases hi : ∃ d ∈ D B, 2 ≤ r B d ∧ 2 ≤ r B (d+d)
  · obtain ⟨d,hd,hh⟩ := hi
    obtain ⟨C,hc,h0,h1,h3,hx,hy⟩ :=
      through_three h.2.1 h2 (mem_D.mp hd).1 (by omega)
    exact ⟨C,hc,h0,h1,h3,by omega⟩
  · have hw : ∀ d ∈ D B, 4*(r B d*r B (d+d)) ≤ 3*r B d + 3*r B (d+d) := by
      intro d hd
      have hz := (mem_D.mp hd).1
      have hx := half h.2.1 hz
      have hy := half h.2.1 (h2.nonzero hz)
      have hno : ¬ (2 ≤ r B d ∧ 2 ≤ r B (d+d)) := fun hh => hi ⟨d,hd,hh⟩
      have hx' : r B d ≤ 3 := by omega
      have hy' : r B (d+d) ≤ 3 := by omega
      interval_cases r B d <;> interval_cases r B (d+d) <;> omega
    have hg := sum_le_sum hw
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,r_mass] at hg
    change 4*E B ≤ _ at hg
    have hle := change_scale B (fun x => x) rfl (fun d => d+d) h2 (zero_add _)
    rw [r_mass] at hle
    omega

end Reflection
