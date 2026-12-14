module

public import Mills017.EliminateOutside

@[expose] public section

open Finset L14

namespace Mills017.EqualityData

variable (z : EqualityData)

/-- At weight nine a five-edge exhausts its load capacity, so every other edge meets it once. -/
theorem saturatedFive (a : Edge) (ha : a ∈ z.s) (hr : a.card = 5) (hw : z.w a = 9) :
    (∀ x ∈ a, load z.s z.w x = 21) ∧
      (∀ p ∈ z.s, p ≠ a → (a ∩ p).card = 1) := by
  have overlap := edgeLoadOverlap z.s z.w 69 z.hm a ha
  norm_num [hr, hw] at overlap
  have nonneg (p : Edge) (hp : p ∈ z.s.erase a) :
      0 ≤ (((a ∩ p).card : ℝ) - 1) * z.w p := by
    have h : (1 : ℝ) ≤ ((a ∩ p).card : ℝ) := by
      exact_mod_cast card_pos.mpr (z.hi a ha p (mem_erase.mp hp).2)
    exact mul_nonneg (sub_nonneg.mpr h) (z.hw p (mem_erase.mp hp).2).le
  have ho := sum_nonneg nonneg
  have hc := sumLoadsCap z.s z.w 21 z.hc a
  norm_num [hr] at hc
  constructor
  · intro x hx
    have hs : (∑ y ∈ a, z.slack y) = 0 := by
      simp only [slack, sum_sub_distrib, sum_const, nsmul_eq_mul, hr, Nat.cast_ofNat]
      linarith
    have h := single_le_sum (fun y (_ : y ∈ a) => z.slackNonneg y) hx
    rw [hs] at h
    have hzero : z.slack x = 0 := le_antisymm h (z.slackNonneg x)
    unfold slack at hzero
    linarith
  · intro p hp hne
    have h := single_le_sum nonneg (mem_erase.mpr ⟨hne, hp⟩)
    have heq : (((a ∩ p).card : ℝ) - 1) * z.w p = 0 :=
      le_antisymm (by linarith) (nonneg p (mem_erase.mpr ⟨hne, hp⟩))
    have hz : ((a ∩ p).card : ℝ) - 1 = 0 :=
      (mul_eq_zero.mp heq).resolve_right (ne_of_gt (z.hw p hp))
    exact_mod_cast (sub_eq_zero.mp hz : ((a ∩ p).card : ℝ) = 1)

/-- A pair of saturated five-edges cannot be the whole high family with at most twelve quads. -/
theorem false_of_saturatedPair (hf : z.F.card ≤ 12) {a b : Edge} (hne : a ≠ b)
    (hg : z.G = {a,b}) (ha : a.card = 5)
    (wa : z.w a = 9) : False := by
  have hag : a ∈ z.G := by simp [hg]
  have hbg : b ∈ z.G := by simp [hg]
  have has := z.highSubset hag
  have hbs := z.highSubset hbg
  obtain ⟨hloads, honce⟩ := z.saturatedFive a has ha wa
  obtain ⟨x, hx⟩ := card_eq_one.mp (honce b hbs hne.symm)
  have hxab : x ∈ a ∧ x ∈ b := mem_inter.mp (hx.symm ▸ mem_singleton_self x)
  let e := a.erase x
  let f := z.F.filter (fun p => x ∉ p)
  have he : e.card = 4 := by simp [e, card_erase_of_mem hxab.1, ha]
  have hbound (y : Fin 14) (hy : y ∈ e) : 3 ≤ (f.filter (fun p => y ∈ p)).card := by
    have hya := (mem_erase.mp hy).2
    have hyx := (mem_erase.mp hy).1
    have hyb : y ∉ b := by
      intro hyb
      have hm := mem_inter.mpr ⟨hya, hyb⟩
      rw [hx, mem_singleton] at hm
      exact hyx hm
    have hxnot (p : Edge) (hp : p ∈ z.F) (hyp : y ∈ p) : x ∉ p := by
      intro hxp
      have hn : p ≠ a := fun h => disjoint_left.mp z.disjointFG hp (h.symm ▸ hag)
      have htwo : ({x,y} : Edge) ⊆ a ∩ p := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_inter.mpr ⟨hxab.1, hxp⟩
        · obtain rfl := mem_singleton.mp hi
          exact mem_inter.mpr ⟨hya, hyp⟩
      have hh := card_le_card htwo
      simp [hyx.symm, honce p (z.fourSubset hp) hn] at hh
    have hhigh : load z.G z.w y = 9 := by simp [load, hg, hne, wa, hya, hyb]
    have hpart := z.sum_parts (fun p => if y ∈ p then z.w p else 0)
    change load z.F z.w y + load z.G z.w y = load z.s z.w y at hpart
    have hwlow : load z.F z.w y = 12 := by linarith [hloads y hya]
    have hfilter : f.filter (fun p => y ∈ p) = z.F.filter (fun p => y ∈ p) := by
      ext p
      simp only [f, mem_filter]
      exact ⟨fun ⟨⟨hF, _⟩, hy⟩ => ⟨hF, hy⟩,
        fun ⟨hF, hy⟩ => ⟨⟨hF, hxnot p hF hy⟩, hy⟩⟩
    have hmass : load z.F z.w y ≤ ((f.filter (fun p => y ∈ p)).card : ℝ) * 5 := by
      rw [load, ← sum_filter, ← hfilter]
      calc
        _ ≤ ∑ _p ∈ f.filter (fun p => y ∈ p), (5 : ℝ) :=
          sum_le_sum fun p hp => z.weightFour p (mem_filter.mp (mem_filter.mp hp).1).1
        _ = _ := by simp
    by_contra! h
    have htwo : ((f.filter (fun p => y ∈ p)).card : ℝ) ≤ 2 := by exact_mod_cast (show (f.filter (fun p => y ∈ p)).card ≤ 2 by omega)
    linarith
  have hlarge : (12 : ℝ) ≤ ∑ y ∈ e, load f (fun _ => (1 : ℝ)) y := by
    calc
      _ = ∑ _y ∈ e, (3 : ℝ) := by norm_num [he]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        simpa [load, ← sum_filter] using (show (3 : ℝ) ≤ ((f.filter (fun p => i ∈ p)).card : ℝ) by
          exact_mod_cast hbound i hi)
  have hsmall : (∑ y ∈ e, load f (fun _ => (1 : ℝ)) y) ≤ (f.card : ℝ) := by
    rw [sumLoadsOn]
    calc
      _ ≤ ∑ _p ∈ f, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hpF := (mem_filter.mp hp).1
        have hn : p ≠ a := fun h => disjoint_left.mp z.disjointFG hpF (h.symm ▸ hag)
        norm_num
        exact_mod_cast (card_le_card (inter_subset_inter (erase_subset x a) (Subset.rfl : p ⊆ p))).trans
          (honce p (z.fourSubset hpF) hn).le
      _ = _ := by simp
  obtain ⟨p, hp⟩ := card_pos.mp (z.fourAtVertex x)
  have hsub : f ⊆ z.F.erase p := by
    intro q hq
    obtain ⟨hqF, hqx⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun h => hqx (h.symm ▸ (mem_filter.mp hp).2), hqF⟩
  have hsmallCard := card_le_card hsub
  rw [card_erase_of_mem (mem_filter.mp hp).1] at hsmallCard
  have hs : (f.card : ℝ) ≤ 11 := by exact_mod_cast (show f.card ≤ 11 by omega)
  linarith

end Mills017.EqualityData
