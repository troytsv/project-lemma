module

public import Mills018.Threshold.Base

@[expose] public section
open Finset L14
namespace Mills018.Threshold.Near

theorem quint_inter_eq_one (z : Near) {a b : Edge} (hne : a ≠ b) (ha : a ∈ z.G)
    (hb : b ∈ z.G) (hr : a.card = 5) (hB : 16044-4*z.w a < z.w b) :
    (a ∩ b).card = 1 := by
  have haS := z.highSubset ha
  have hbS := z.highSubset hb
  let charge (p : Edge) := (((a ∩ p).card : ℝ) - 1) * z.w p
  have nonneg (p : Edge) (hp : p ∈ z.s.erase a) : 0 ≤ charge p := by
    have hpS := mem_of_mem_erase hp
    have hit : (1 : ℝ) ≤ (a ∩ p).card := by
      exact_mod_cast card_pos.mpr (z.hi a haS p hpS)
    exact mul_nonneg (sub_nonneg.mpr hit) (z.hw p hpS).le
  have budget := edgeLoadOverlap z.s z.w 30576 z.hm a haS
  change _ = _ + _ + ∑ p ∈ z.s.erase a, charge p at budget
  have capped := sumLoadsCap z.s z.w 9324 z.hc a
  norm_num [hr] at budget capped
  have one := card_pos.mpr (z.hi a haS b hbS)
  by_contra h
  have two : (2 : ℝ) ≤ (a ∩ b).card := by
    exact_mod_cast (show 2 ≤ (a ∩ b).card by omega)
  have bound := single_le_sum nonneg (mem_erase.mpr ⟨hne.symm,hbS⟩)
  dsimp [charge] at bound
  nlinarith [mul_nonneg (sub_nonneg.mpr two) (z.hw b hbS).le]

/-- A nearly saturated five-edge forces three distinct singly attached four-edges
at each of its four vertices away from a second heavy pattern. -/
theorem quint_pack (z : Near) {a b : Edge} (hne : a ≠ b) (ha : a ∈ z.G)
    (hb : b ∈ z.G) (hr : a.card = 5) (hB : 16044-4*z.w a < z.w b)
    (hload : 4480 < 9324-z.w a-(z.H-z.w a-z.w b)-(16044-4*z.w a)) :
    13 ≤ z.F.card := by
  classical
  let charge (p : Edge) := (((a ∩ p).card : ℝ) - 1) * z.w p
  let penalty := ∑ p ∈ z.s.erase a, charge p
  have haS := z.highSubset ha
  have nonneg (p : Edge) (hp : p ∈ z.s.erase a) : 0 ≤ charge p := by
    have hpS := (mem_erase.mp hp).2
    have h : (1 : ℝ) ≤ (a ∩ p).card := by
      exact_mod_cast card_pos.mpr (z.hi a haS p hpS)
    exact mul_nonneg (sub_nonneg.mpr h) (z.hw p hpS).le
  have budget : (∑ i ∈ a, z.slack i) + penalty = 16044-4*z.w a := by
    have eq := edgeLoadOverlap z.s z.w 30576 z.hm a haS
    dsimp only [penalty,charge]
    simp only [slack,sum_sub_distrib,sum_const,nsmul_eq_mul,hr,Nat.cast_ofNat] at eq ⊢
    linarith
  have hab := z.quint_inter_eq_one hne ha hb hr hB
  obtain ⟨x,hx⟩ := card_eq_one.mp hab
  have hxab : x ∈ a ∧ x ∈ b := mem_inter.mp (hx.symm ▸ mem_singleton_self x)
  let e := a.erase x
  let f := z.F.filter fun p => (a ∩ p).card = 1 ∧ x ∉ p
  have he : e.card = 4 := by simp [e,card_erase_of_mem hxab.1,hr]
  have deg (y : Fin 14) (hy : y ∈ e) : 3 ≤ (f.filter (fun p => y ∈ p)).card := by
    have hya := (mem_erase.mp hy).2
    have hyx := (mem_erase.mp hy).1
    have hyb : y ∉ b := by
      intro h
      have hy' := mem_inter.mpr ⟨hya,h⟩
      rw [hx,mem_singleton] at hy'
      exact hyx hy'
    have hG : load z.G z.w y ≤ z.H-z.w b := by
      have hu : (∑ p ∈ z.G.erase b, if y ∈ p then z.w p else 0) ≤ ∑ p ∈ z.G.erase b, z.w p := by
        apply sum_le_sum
        intro p hp
        split_ifs
        · exact le_rfl
        · exact (z.hw p (z.highSubset (mem_erase.mp hp).2)).le
      have left := sum_erase_add z.G (fun p => if y ∈ p then z.w p else 0) hb
      have right := sum_erase_add z.G z.w hb
      simp only [ite_eq_right hyb,add_zero] at left
      change (∑ p ∈ z.G, if y ∈ p then z.w p else 0) ≤ (∑ p ∈ z.G,z.w p)-z.w b
      linarith
    have sub : z.F ⊆ z.s.erase a := by
      intro p hp
      exact mem_erase.mpr ⟨fun h => disjoint_left.mp z.disjointFG hp (h ▸ ha), z.fourSubset hp⟩
    have hpbound : (∑ p ∈ z.F, charge p) ≤ penalty :=
      sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nonneg p hp)
    have low : load z.F z.w y ≤ load f z.w y + penalty := by
      have t : (∑ p ∈ z.F, if y ∈ p then z.w p else 0) ≤
          (∑ p ∈ z.F, if (a ∩ p).card = 1 ∧ x ∉ p then (if y ∈ p then z.w p else 0) else 0) +
          ∑ p ∈ z.F, charge p := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro p hp
        split_ifs with h1 h2 h3 <;> try linarith [nonneg p (sub hp)]
        have card2 : 2 ≤ (a ∩ p).card := by
          have pos := card_pos.mpr (z.hi a haS p (z.fourSubset hp))
          by_contra! h
          have once : (a ∩ p).card = 1 := by omega
          apply h2 ⟨once,?_⟩
          intro hxp
          have inc : ({x,y} : Edge) ⊆ a ∩ p := by
            simp [insert_subset_iff,hxab.1,hxp,hya,h1]
          have := card_le_card inc
          simp [hyx.symm,once] at this
        have real2 : (2 : ℝ) ≤ (a ∩ p).card := by exact_mod_cast card2
        dsimp only [charge]
        nlinarith [mul_nonneg (sub_nonneg.mpr real2) (z.hw p (z.fourSubset hp)).le]
      simpa only [load,f,sum_filter] using t.trans (add_le_add le_rfl hpbound)
    have hs := single_le_sum (fun i (_ : i ∈ a) => z.slackNonneg i) hya
    have parts := z.sum_parts (fun p => if y ∈ p then z.w p else 0)
    change load z.F z.w y + load z.G z.w y = load z.s z.w y at parts
    change 9324-load z.s z.w y ≤ _ at hs
    have needed : 4480 < load f z.w y := by linarith
    have upper : load f z.w y ≤ ((f.filter (fun p => y ∈ p)).card : ℝ)*2240 := by
      rw [load,← sum_filter]
      calc
        _ ≤ ∑ _p ∈ f.filter (fun p => y ∈ p), (2240:ℝ) := sum_le_sum fun p hp =>
          z.weightFour p (mem_filter.mp (mem_filter.mp hp).1).1
        _ = _ := by simp
    by_contra! bad
    have two : ((f.filter (fun p => y ∈ p)).card : ℝ) ≤ 2 := by exact_mod_cast (show (f.filter (fun p => y ∈ p)).card ≤ 2 by omega)
    linarith
  have large : (12 : ℝ) ≤ ∑ y ∈ e, load f (fun _ => (1 : ℝ)) y := by
    calc
      _ = ∑ _y ∈ e, (3 : ℝ) := by norm_num [he]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        simpa [load,←sum_filter] using (show (3 : ℝ) ≤ ((f.filter (fun p => i ∈ p)).card : ℝ) by exact_mod_cast deg i hi)
  have small : (∑ y ∈ e, load f (fun _ => (1 : ℝ)) y) ≤ (f.card : ℝ) := by
    rw [sumLoadsOn]
    calc
      _ ≤ ∑ _p ∈ f, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        simp only [mul_one]
        exact_mod_cast (card_le_card (inter_subset_inter (erase_subset x a) (Subset.rfl : p ⊆ p))).trans
          (mem_filter.mp hp).2.1.le
      _ = _ := by simp
  obtain ⟨p,hp⟩ := card_pos.mp (z.fourAtVertex x)
  have sub : f ⊆ z.F.erase p := by
    intro q hq
    obtain ⟨hf,_,hn⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun h => hn (h.symm ▸ (mem_filter.mp hp).2),hf⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_filter.mp hp).1] at bound
  have twelve : 12 ≤ f.card := by exact_mod_cast large.trans small
  omega
end Mills018.Threshold.Near
