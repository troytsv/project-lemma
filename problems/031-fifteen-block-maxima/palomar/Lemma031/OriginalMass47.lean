module

public import Lemma031.OriginalTriple47

@[expose] public section

open Finset
namespace Stars15.Envelope

/-- Restrict to the active sites of the chosen rows, while keeping the
weights and the full pattern set s unchanged. -/
def triples (s F : Family) := s.filter (fun p => (active F ∩ p).card = 3)

theorem trim_hits {F : Family} {P : Edge} (hit : ∀ p ∈ F, (P ∩ p).Nonempty) :
    ∀ p ∈ F, ((active F ∩ P) ∩ p).Nonempty := by
  intro p hp
  obtain ⟨x,hx⟩ := hit p hp
  obtain ⟨xp,xr⟩ := mem_inter.mp hx
  have xa : x ∈ active F :=
    mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,xr⟩⟩⟩
  exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xp⟩,xr⟩⟩

theorem Rows.three_min {F : Family} (h : Rows F) {P : Edge}
    (hit : ∀ p ∈ F, (P ∩ p).Nonempty) : 3 ≤ (active F ∩ P).card := by
  have low : ∀ p ∈ F, 1 ≤ ((active F ∩ P) ∩ p).card :=
    fun p hp => card_pos.mpr (trim_hits hit p hp)
  have count := sum_le_sum low
  rw [sum_const, smul_eq_mul, h.nine, Inverse.incidences_one] at count
  have cap := sum_le_sum (s := active F ∩ P) (fun i _ => h.degree_cap i)
  rw [sum_const, smul_eq_mul] at cap
  omega

theorem total_cap {s : Family} {w : Edge → ℝ} {C : ℝ}
    (cap : ∀ i, load s w i ≤ C) (P : Edge) :
    (∑ q ∈ s, ((P ∩ q).card : ℝ) * w q) ≤ P.card * C := by
  have lim := sum_le_sum (s := P) (fun x _ => cap x)
  rw [sum_const,nsmul_eq_mul] at lim
  rw [Inverse.load_sum]
  exact lim

theorem Rows.triple_mass {s F : Family} (h : Rows F) {w : Edge → ℝ} {C : ℝ}
    (sub : F ⊆ s) (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ q ∈ s, 0 ≤ w q) (cap : ∀ i, load s w i ≤ C) :
    4 * (∑ q ∈ s, w q) ≤ (active F).card * C + ∑ q ∈ triples s F, w q := by
  have lower (q : Edge) (hq : q ∈ s) :
      4 * w q ≤ ((active F ∩ q).card : ℝ) * w q +
        (if (active F ∩ q).card = 3 then w q else 0) := by
    have a := h.three_min (fun p hp => hi q hq p (sub hp))
    split
    · next eq => rw [eq]; norm_num; linarith
    · next ne =>
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 4 ≤ (active F ∩ q).card by omega)) (pos q hq)
  have z := sum_le_sum lower
  rw [← mul_sum,sum_add_distrib] at z
  rw [triples,sum_filter]
  exact z.trans (add_le_add_left (total_cap cap (active F)) _)

/-- Count the extra contacts with a fixed member P in addition to the
single contact guaranteed by intersection throughout s. -/
theorem extra_cap {s t : Family} {w : Edge → ℝ} {C : ℝ}
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) (pos : ∀ q ∈ s, 0 ≤ w q)
    (cap : ∀ i, load s w i ≤ C) {P : Edge} (hp : P ∈ s)
    (sub : t ⊆ s) (k : ℕ) (high : ∀ q ∈ t, k + 1 ≤ (P ∩ q).card) :
    (∑ q ∈ s, w q) + k * (∑ q ∈ t, w q) ≤ P.card * C := by
  have lower : (∑ q ∈ t, (k : ℝ) * w q) ≤
      ∑ q ∈ s, (((P ∩ q).card : ℝ) - 1) * w q := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · apply sum_le_sum
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (pos _ (sub hq))
      rw [le_sub_iff_add_le]
      exact_mod_cast high q hq
    · intro q hq _
      apply mul_nonneg _ (pos q hq)
      apply sub_nonneg.mpr
      exact_mod_cast (show 1 ≤ (P ∩ q).card from card_pos.mpr (hi P hp q hq))
  simp only [← mul_sum,sub_mul,one_mul,sum_sub_distrib] at lower
  linarith [total_cap cap P]

end Stars15.Envelope
