module

public import Mills018.Threshold.ManyRanks
public import Mills018.Threshold.Quint

@[expose] public section

open Finset L14

namespace Mills018.Threshold.Near

private theorem sumIncidences (f : Finset Edge) (u : Edge) :
    (∑ x ∈ u, (f.filter (fun p => x ∈ p)).card) =
      ∑ p ∈ f, (p ∩ u).card := by
  have h := sumLoadsOn f (fun _ => (1 : ℝ)) u
  simp only [load, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, inter_comm u] at h
  exact_mod_cast h

private theorem localPigeonhole (f : Finset Edge) (y u : Edge)
    (hy : y.card = 4) (hu : u.card = 5)
    (hyHit : ∀ p ∈ f, (p ∩ y).card = 1)
    (huHit : ∀ p ∈ f, (p ∩ u).card = 2)
    (hlin : ∀ x ∈ y, ∀ v ∈ u, ∀ p ∈ f, ∀ q ∈ f,
      x ∈ p ∩ q → v ∈ p ∩ q → p = q) :
    f.card ≤ 8 := by
  have hsmall (x : Fin 14) (hx : x ∈ y) : (f.filter (fun p => x ∈ p)).card ≤ 2 := by
    let fx := f.filter (fun p => x ∈ p)
    have hunique (z : Fin 14) (hz : z ∈ u) : (fx.filter (fun p => z ∈ p)).card ≤ 1 := by
      rw [card_le_one]
      intro p hp q hq
      obtain ⟨⟨hp, hxp⟩, hzp⟩ := (mem_filter.mp hp).imp (fun h => mem_filter.mp h) id
      obtain ⟨⟨hq, hxq⟩, hzq⟩ := (mem_filter.mp hq).imp (fun h => mem_filter.mp h) id
      exact hlin x hx z hz p hp q hq (mem_inter.mpr ⟨hxp, hxq⟩) (mem_inter.mpr ⟨hzp, hzq⟩)
    have h := sumIncidences fx u
    have hright : (∑ p ∈ fx, (p ∩ u).card) = fx.card * 2 := by
      calc
        _ = ∑ _p ∈ fx, 2 := sum_congr rfl (fun p hp => huHit p (mem_filter.mp hp).1)
        _ = _ := by simp [Nat.mul_comm]
    have hupper : (∑ x ∈ u, (fx.filter (fun p => x ∈ p)).card) ≤ 5 := by
      calc
        _ ≤ ∑ _x ∈ u, 1 := sum_le_sum hunique
        _ = _ := by simp [hu]
    rw [hright] at h
    change fx.card ≤ 2
    omega
  have h := sumIncidences f y
  have hright : (∑ p ∈ f, (p ∩ y).card) = f.card := by
    calc
      _ = ∑ _p ∈ f, 1 := sum_congr rfl hyHit
      _ = _ := by simp
  rw [hright] at h
  have hupper : (∑ x ∈ y, (f.filter (fun p => x ∈ p)).card) ≤ 8 := by
    calc
      _ ≤ ∑ _x ∈ y, 2 := sum_le_sum hsmall
      _ = _ := by simp [hy]
  omega

private theorem localRepeatedPair (f : Finset Edge) (y u : Edge)
    (hy : y.card = 4) (hu : u.card = 5)
    (hyHit : ∀ p ∈ f, (p ∩ y).card = 1)
    (huHit : ∀ p ∈ f, (p ∩ u).card = 2) (hn : 9 ≤ f.card) :
    ∃ p ∈ f, ∃ q ∈ f, p ≠ q ∧ ∃ x ∈ y, ∃ v ∈ u, x ∈ p ∩ q ∧ v ∈ p ∩ q := by
  by_contra! missing
  have bound := localPigeonhole f y u hy hu hyHit huHit (by
    intro x hx v hv p hp q hq hx' hv'
    by_contra! hne
    exact missing p hp q hq hne x hx v hv hx' hv')
  omega

private theorem outsideCounts (p a b : Edge) (hp : p.card = 4)
    (ha : (p ∩ a).Nonempty) (hb : (p ∩ b).Nonempty) :
    let u := univ \ (a ∪ b)
    (p ∩ u).card ≤ 3 ∧
      (Disjoint p (a ∩ b) → (p ∩ u).card ≤ 2) ∧
      ((p ∩ u).card = 2 → Disjoint p (a ∩ b) → (p ∩ a).card = 1 ∧ (p ∩ b).card = 1) := by
  let u : Edge := univ \ (a ∪ b)
  have heq : p ∩ u = p \ (a ∪ b) := by
    ext x
    simp [u]
  have hsum : (p ∩ u).card + (p ∩ (a ∪ b)).card = 4 := by
    rw [heq, card_sdiff_add_card_inter, hp]
  have hpos : 0 < (p ∩ (a ∪ b)).card :=
    card_pos.mpr (ha.mono fun _ hx => mem_inter.mpr
      ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩)
  have hab (hd : Disjoint p (a ∩ b)) :
      (p ∩ (a ∪ b)).card = (p ∩ a).card + (p ∩ b).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint]
    rw [disjoint_left] at hd ⊢
    intro x hx hy
    obtain ⟨hxp, hxa⟩ := mem_inter.mp hx
    exact hd hxp (mem_inter.mpr ⟨hxa, (mem_inter.mp hy).2⟩)
  change (p ∩ u).card ≤ 3 ∧
    (Disjoint p (a ∩ b) → (p ∩ u).card ≤ 2) ∧
    ((p ∩ u).card = 2 → Disjoint p (a ∩ b) → (p ∩ a).card = 1 ∧ (p ∩ b).card = 1)
  refine ⟨by omega, ?_, ?_⟩
  · intro hd
    have hpa := card_pos.mpr ha
    have hpb := card_pos.mpr hb
    have h := hab hd
    omega
  · intro hpu hd
    have hpa := card_pos.mpr ha
    have hpb := card_pos.mpr hb
    have h := hab hd
    constructor <;> omega

private theorem repeatedWeight (z : Near) (p q : Edge) (hp : p ∈ z.F)
    (hq : q ∈ z.s) (hne : q ≠ p) {m : ℕ} (hr : m + 1 ≤ (p ∩ q).card) :
    (m : ℝ) * z.w q ≤ 3 * z.deficit p := by
  have hq' := mem_erase.mpr ⟨hne, hq⟩
  have hterm : (m : ℝ) * z.w q ≤ (((p ∩ q).card : ℝ) - 1) * z.w q := by
    have hr' : (m : ℝ) + 1 ≤ ((p ∩ q).card : ℝ) := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_right (by linarith) (z.hw q hq).le
  have hsum :
      (((p ∩ q).card : ℝ) - 1) * z.w q ≤
        ∑ r ∈ z.s.erase p, (((p ∩ r).card : ℝ) - 1) * z.w r := by
    apply single_le_sum _ hq'
    intro r hr
    have hrs := (mem_erase.mp hr).2
    have hc : (1 : ℝ) ≤ ((p ∩ r).card : ℝ) := by
      exact_mod_cast card_pos.mpr (z.hi p (z.fourSubset hp) r hrs)
    exact mul_nonneg (sub_nonneg.mpr hc) (z.hw r hrs).le
  exact hterm.trans (hsum.trans (z.overlap p hp))

private theorem repeatBudget (z : Near) (f : Finset Edge) (hf : f ⊆ z.F)
    (hcut : (∑ p ∈ f, z.deficit p) ≤ 1148) {p q : Edge}
    (hp : p ∈ f) (hq : q ∈ f) (hpq : p ≠ q) (hpair : 2 ≤ (p ∩ q).card) :
    (p ∩ q).card ≤ 2 ∧
      ∀ r ∈ f, ∀ s ∈ f, r ≠ s → 2 ≤ (r ∩ s).card → r = p ∧ s = q ∨ r = q ∧ s = p := by
  have nonnegative (v : Edge) (hv : v ∈ f) : 0 ≤ z.deficit v := z.deficitNonneg v (hf hv)
  have support {v : Edge} (hv : v ∈ f) : v ∈ z.s := z.fourSubset (hf hv)
  have pairSmall : z.deficit p + z.deficit q ≤ 1148 := by
    have sub : ({p,q} : Finset Edge) ⊆ f := by simp [insert_subset_iff, hp, hq]
    simpa [hpq] using
      (sum_le_sum_of_subset_of_nonneg sub (fun v hv _ => nonnegative v hv)).trans hcut
  have overlap (r s : Edge) (hr : r ∈ f) (hs : s ∈ f) (hne : r ≠ s)
      (h : 2 ≤ (r ∩ s).card) : z.w s ≤ 3 * z.deficit r := by
    simpa using repeatedWeight z r s (hf hr) (support hs) hne.symm (m := 1) h
  have reversed : 2 ≤ (q ∩ p).card := by simpa [inter_comm] using hpair
  have pairLarge : 1120 ≤ z.deficit p + z.deficit q := by
    have hp' := overlap p q hp hq hpq hpair
    have hq' := overlap q p hq hp hpq.symm reversed
    simp only [Near.deficit] at hp' hq' ⊢
    linarith
  constructor
  · by_contra! hh
    have hh' : 3 ≤ (p ∩ q).card := by omega
    have hr : 3 ≤ (q ∩ p).card := by simpa [inter_comm] using hh'
    have hp' := repeatedWeight z p q (hf hp) (support hq) hpq.symm (m := 2) hh'
    have hq' := repeatedWeight z q p (hf hq) (support hp) hpq (m := 2) hr
    norm_num [Near.deficit] at hp' hq' pairSmall
    linarith
  · have endpoint (r s : Edge) (hr : r ∈ f) (hs : s ∈ f) (hne : r ≠ s)
        (h : 2 ≤ (r ∩ s).card) : r = p ∨ r = q := by
      by_contra! hnot
      obtain ⟨hrp, hrq⟩ := hnot
      have sub : ({p,q,r} : Finset Edge) ⊆ f := by simp [insert_subset_iff, hp, hq, hr]
      have hsum := (sum_le_sum_of_subset_of_nonneg sub (fun v hv _ => nonnegative v hv)).trans hcut
      simp [hpq, hrp.symm, hrq.symm] at hsum
      have hds := (single_le_sum (fun v hv => nonnegative v hv) hs).trans hcut
      have repeated := overlap r s hr hs hne h
      change 2240 - z.w s ≤ 1148 at hds
      linarith
    intro r hr s hs hne h
    have hrev : 2 ≤ (s ∩ r).card := by simpa [inter_comm] using h
    rcases endpoint r s hr hs hne h with h1 | h1 <;>
      rcases endpoint s r hs hr hne.symm hrev with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
    · exact (hne (h1.trans h2.symm)).elim

set_option maxHeartbeats 1500000 in
private theorem two_quints_impossible (z : Near) (hf : z.F.card = 12) {a b : Edge} (hne : a ≠ b)
    (hg : z.G = {a, b}) (ha : a.card = 5) (hb : b.card = 5) : False := by
  let j := a ∩ b
  let u : Edge := univ \ (a ∪ b)
  have hag : a ∈ z.G := by simp [hg]
  have hbg : b ∈ z.G := by simp [hg]
  have has := z.highSubset hag
  have hbs := z.highSubset hbg
  have hfg : z.s = insert a (insert b z.F) := by
    rw [← z.unionFG, hg]
    ext p
    simp
  have hload (x : Fin 14) :
      load z.s z.w x = load z.F z.w x + (if x ∈ a then z.w a else 0) +
        (if x ∈ b then z.w b else 0) := by
    have haf : a ∉ z.F := by
      intro h
      have hk := (z.mem_F.mp h).2
      omega
    have hbf : b ∉ z.F := by
      intro h
      have hk := (z.mem_F.mp h).2
      omega
    simp only [load, hfg]
    rw [sum_insert (by simpa [hne] using haf), sum_insert hbf]
    ring
  have hH : z.H = z.w a + z.w b := by simp [Near.H, hg, hne]
  have hD : z.D = z.H - 3696 := by norm_num [Near.D, hf]; ring
  have hE : z.E = z.H := by
    rw [z.excessHigh, hg]
    norm_num [ha, hb, hne, hH]
  have hS : z.H + z.S = 8232 := by norm_num [Near.S, ← hE]
  have hHlt : z.H ≤ 8232 := by
    rw [← hE]
    exact z.excess_le
  have hDlt : z.D ≤ 4536 := by linarith [z.hW]
  have hjpos : 0 < j.card := card_pos.mpr (z.hi a has b hbs)
  have huj : u.card = 4 + j.card := by
    have hpart := card_union_add_card_inter a b
    change (a ∪ b).card + j.card = a.card + b.card at hpart
    have hcompl : u.card + (a ∪ b).card = 14 := by
      simpa only [union_eq_left.mpr (subset_univ (a ∪ b)), card_univ, Fintype.card_fin] using
        card_sdiff_add_card (univ : Edge) (a ∪ b)
    omega
  have hcounts (p : Edge) (hp : p ∈ z.F) :
      (p ∩ u).card ≤ 3 ∧
        (Disjoint p (a ∩ b) → (p ∩ u).card ≤ 2) ∧
        ((p ∩ u).card = 2 → Disjoint p (a ∩ b) → (p ∩ a).card = 1 ∧ (p ∩ b).card = 1) :=
    outsideCounts p a b (z.mem_F.mp hp).2
      (z.hi p (z.fourSubset hp) a has) (z.hi p (z.fourSubset hp) b hbs)
  have houtside (x : Fin 14) (hx : x ∈ u) (p : Edge) (hp : p ∈ z.G) : x ∉ p := by
    have hx' : x ∉ a ∧ x ∉ b := by simpa [u, not_or] using hx
    rw [hg] at hp
    simpa using (mem_insert.mp hp).elim
      (fun h => h.symm ▸ hx'.1) (fun h => (mem_singleton.mp h).symm ▸ hx'.2)
  have hu5 (x : Fin 14) (hx : x ∈ u) : 5 ≤ z.degree x := z.star x (houtside x hx)
  have hdeflo :
      1876 * (u.card : ℝ) ≤ ∑ p ∈ z.F, ((p ∩ u).card : ℝ) * z.deficit p := by
    calc
      _ = ∑ _x ∈ u, (1876 : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ u, load z.F z.deficit x := by
        apply sum_le_sum
        intro x hx
        have hdeg : (5 : ℝ) ≤ z.degree x := by exact_mod_cast hu5 x hx
        linarith [z.deficitAt x, z.lowCap x]
      _ = _ := by simpa [inter_comm u] using sumLoadsOn z.F z.deficit u
  have hdefcoarse := z.outsideDeficit u ⟨a, hag⟩ houtside
  by_cases hj2 : 2 ≤ j.card
  · have hu6 : 6 ≤ u.card := by omega
    let f3 := z.F.filter (fun p => (p ∩ u).card = 3)
    have hinc := sumIncidences z.F u
    have hlo : 5 * u.card ≤ ∑ p ∈ z.F, (p ∩ u).card := by
      rw [← hinc]
      calc
        _ = ∑ _x ∈ u, 5 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum hu5
    have hup : (∑ p ∈ z.F, (p ∩ u).card) ≤ 24 + f3.card := by
      calc
        _ ≤ ∑ p ∈ z.F, (2 + if (p ∩ u).card = 3 then 1 else 0) := by
          apply sum_le_sum
          intro p hp
          have h := (hcounts p hp).1
          split_ifs <;> omega
        _ = _ := by simp [sum_add_distrib, hf, f3]
    have hf3 : 5 * j.card ≤ 4 + f3.card := by omega
    have hd3 : (∑ p ∈ f3, z.deficit p) ≤ z.D := by
      rw [← z.sum_deficit]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
        z.deficitNonneg p hp
    have hw3 : (∑ p ∈ f3, z.w p) = 2240 * (f3.card : ℝ) - ∑ p ∈ f3, z.deficit p := by
      simp [Near.deficit, sum_sub_distrib, nsmul_eq_mul]
      ring
    have hbig : 11200 * (j.card : ℝ) - 8960 - z.D ≤ ∑ p ∈ f3, z.w p := by
      have h : (5 : ℝ) * (j.card : ℝ) ≤ 4 + (f3.card : ℝ) := by exact_mod_cast hf3
      linarith
    have hbound : (∑ p ∈ f3, z.w p) ≤ ∑ x ∈ j, load z.F z.w x := by
      rw [sumLoadsOn]
      calc
        _ ≤ ∑ p ∈ f3, ((j ∩ p).card : ℝ) * z.w p := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpf, hpc⟩ := mem_filter.mp hp
          have hn : (j ∩ p).Nonempty := by
            by_contra h
            have hd : Disjoint p (a ∩ b) := by
              rw [disjoint_iff_inter_eq_empty, inter_comm]
              exact not_nonempty_iff_eq_empty.mp h
            have hh := (hcounts p hpf).2.1 hd
            omega
          have hcard : (1 : ℝ) ≤ ((j ∩ p).card : ℝ) := by exact_mod_cast card_pos.mpr hn
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (z.hw p (z.fourSubset hpf)).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.fourSubset hp)).le
    have hu6' : (6 : ℝ) ≤ u.card := by exact_mod_cast hu6
    have hHlower : (7448 : ℝ) ≤ z.H := by linarith
    have hcap : (∑ x ∈ j, load z.F z.w x) ≤ 1876 * (j.card : ℝ) := by
      calc
        _ ≤ ∑ _x ∈ j, (1876 : ℝ) := by
          apply sum_le_sum
          intro x hx
          have ⟨hxa, hxb⟩ := mem_inter.mp hx
          have hh := hload x
          simp [hxa, hxb] at hh
          linarith [z.hc x]
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
    have hj2' : (2 : ℝ) ≤ j.card := by exact_mod_cast hj2
    linarith
  · have hj1 : j.card = 1 := by omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hj1
    have hxab : x ∈ a ∧ x ∈ b := by
      have h : x ∈ j := hx.symm ▸ mem_singleton_self x
      exact mem_inter.mp h
    have hu5card : u.card = 5 := by omega
    let fx := z.F.filter (fun p => x ∈ p)
    let f0 := z.F.filter (fun p => x ∉ p)
    let dx := ∑ p ∈ fx, z.deficit p
    have hpart : fx ∪ f0 = z.F := by ext p; by_cases h : x ∈ p <;> simp [fx, f0, h]
    have hdisj : Disjoint fx f0 := by
      rw [disjoint_left]
      intro p hp hq
      exact (mem_filter.mp hq).2 (mem_filter.mp hp).2
    have hpcard : fx.card + f0.card = 12 := by rw [← card_union_of_disjoint hdisj, hpart, hf]
    have hdpart : dx + (∑ p ∈ f0, z.deficit p) = z.D := by
      dsimp only [dx]
      rw [← sum_union hdisj, hpart, z.sum_deficit]
    have hdx : dx ≤ z.D := by
      have h : 0 ≤ ∑ p ∈ f0, z.deficit p :=
        sum_nonneg (fun p hp => z.deficitNonneg p (mem_filter.mp hp).1)
      linarith
    have hdxload : dx = 2240 * (fx.card : ℝ) - 9324 + z.H + z.slack x := by
      have hh := hload x
      have hl := z.deficitAt x
      have hxload : dx = load z.F z.deficit x := by simp [dx, fx, load, sum_filter]
      rw [hxload]
      simp only [hxab.1, hxab.2, ite_true] at hh
      have heq : z.degree x = fx.card := rfl
      rw [heq] at hl
      linarith [show z.slack x = 9324 - load z.s z.w x from rfl]
    have hmiss (p : Edge) (hp : x ∉ p) : Disjoint p (a ∩ b) := by
      change Disjoint p j
      rw [hx, disjoint_left]
      intro y hyp hyx
      exact hp ((mem_singleton.mp hyx) ▸ hyp)
    have hrefined : (9380 : ℝ) ≤ 2 * z.D + dx := by
      have h := hdeflo
      norm_num [hu5card] at h
      apply h.trans
      calc
        _ ≤ ∑ p ∈ z.F, (2 * z.deficit p + if x ∈ p then z.deficit p else 0) := by
          apply sum_le_sum
          intro p hp
          by_cases hpx : x ∈ p
          · have hc : ((p ∩ u).card : ℝ) ≤ 3 := by exact_mod_cast (hcounts p hp).1
            have hbound := mul_le_mul_of_nonneg_right hc (z.deficitNonneg p hp)
            simp [hpx]
            linarith
          · have hc : ((p ∩ u).card : ℝ) ≤ 2 := by exact_mod_cast (hcounts p hp).2.1 (hmiss p hpx)
            simpa only [ite_eq_right hpx, add_zero] using mul_le_mul_of_nonneg_right hc (z.deficitNonneg p hp)
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, z.sum_deficit, ← sum_filter]
    have hfx2 : fx.card = 2 := by
      have hle : fx.card ≤ 2 := by
        by_contra! h
        have hr : (3 : ℝ) ≤ fx.card := by exact_mod_cast h
        linarith [z.slackNonneg x]
      by_contra h
      have hfxOne : (fx.card : ℝ) ≤ 1 := by exact_mod_cast (show fx.card ≤ 1 by omega)
      have hslack : z.slack x ≤ z.S := by
        rw [← z.sum_slack]
        exact single_le_sum (fun i _ => z.slackNonneg i) (mem_univ x)
      have hS84 : z.S ≤ 420 := by linarith
      have hwa := z.weightFive a hag ha
      have hwb := z.weightFive b hbg hb
      have hpack := z.quint_pack hne hag hbg ha (by linarith) (by linarith)
      omega
    have hsmallD : (∑ p ∈ f0, z.deficit p) ≤ 1148 := by
      norm_num [hfx2] at hdxload
      linarith [z.slackNonneg x]
    let good := f0.filter (fun p => (p ∩ u).card = 2)
    have hgood : 9 ≤ good.card := by
      have hlower : 25 ≤ ∑ p ∈ z.F, (p ∩ u).card := by
        rw [← sumIncidences]
        calc
          _ = ∑ _x ∈ u, 5 := by simp [hu5card]
          _ ≤ _ := sum_le_sum hu5
      have hfront : (∑ p ∈ fx, (p ∩ u).card) ≤ 3 * fx.card := by
        calc
          _ ≤ ∑ _p ∈ fx, 3 := sum_le_sum fun p hp => (hcounts p (mem_filter.mp hp).1).1
          _ = _ := by simp [Nat.mul_comm]
      have hback : (∑ p ∈ f0, (p ∩ u).card) ≤ f0.card + good.card := by
        calc
          _ ≤ ∑ p ∈ f0, (1 + if (p ∩ u).card = 2 then 1 else 0) := by
            apply sum_le_sum
            intro p hp
            obtain ⟨hpF, hpx⟩ := mem_filter.mp hp
            have htwo := (hcounts p hpF).2.1 (hmiss p hpx)
            split_ifs <;> omega
          _ = _ := by simp [sum_add_distrib, good]
      rw [← hpart, sum_union hdisj] at hlower
      omega
    have hinside (p : Edge) (hp : p ∈ good) :
        (p ∩ a.erase x).card = 1 ∧ (p ∩ b.erase x).card = 1 := by
      obtain ⟨hp0, hpu⟩ := mem_filter.mp hp
      obtain ⟨hpF, hpx⟩ := mem_filter.mp hp0
      have eraseHit (s : Edge) : p ∩ s.erase x = p ∩ s := by
        ext y
        by_cases hy : y = x
        · subst y
          simp [hpx]
        · simp [hy]
      simpa [eraseHit] using (hcounts p hpF).2.2 hpu (hmiss p hpx)
    have huHit (p : Edge) (hp : p ∈ good) : (p ∩ u).card = 2 := (mem_filter.mp hp).2
    obtain ⟨p, hp, q, hq, hne', v, hv, i, hi, hvpq, hipq⟩ :=
      localRepeatedPair good (a.erase x) u (by simp [card_erase_of_mem hxab.1, ha]) hu5card
        (fun p hp => (hinside p hp).1) huHit hgood
    obtain ⟨r, hr, s, hs, hrs, w, hw, j', hj', hwrs, hjrs⟩ :=
      localRepeatedPair good (b.erase x) u (by simp [card_erase_of_mem hxab.2, hb]) hu5card
        (fun p hp => (hinside p hp).2) huHit hgood
    have hvA := (mem_erase.mp hv).2
    have hwB := (mem_erase.mp hw).2
    have hvi : v ≠ i := fun eq => (mem_sdiff.mp hi).2 (mem_union_left _ (eq ▸ hvA))
    have hwj : w ≠ j' := fun eq => (mem_sdiff.mp hj').2 (mem_union_right _ (eq ▸ hwB))
    have hvw : v ≠ w := by
      intro eq
      have hmem : v ∈ a ∩ b := mem_inter.mpr ⟨hvA, eq.symm ▸ hwB⟩
      exact (mem_erase.mp hv).1 (mem_singleton.mp (hx ▸ hmem))
    have hwi : w ≠ i := fun eq => (mem_sdiff.mp hi).2 (mem_union_right _ (eq ▸ hwB))
    have two (p q : Edge) (v i : Fin 14) (hv : v ∈ p ∩ q) (hi : i ∈ p ∩ q) (ne : v ≠ i) :
        2 ≤ (p ∩ q).card := by
      have sub : ({v,i} : Edge) ⊆ p ∩ q := by simp [insert_subset_iff, hv, hi]
      simpa [ne] using card_le_card sub
    obtain ⟨bound, unique⟩ := repeatBudget z f0 (filter_subset _ _) hsmallD
      (mem_filter.mp hp).1 (mem_filter.mp hq).1 hne' (two p q v i hvpq hipq hvi)
    have hwpq : w ∈ p ∩ q := by
      rcases unique r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 hrs (two r s w j' hwrs hjrs hwj) with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hwrs
      · simpa [inter_comm] using hwrs
    have sub : ({v,w,i} : Edge) ⊆ p ∩ q := by simp [insert_subset_iff, hvpq, hwpq, hipq]
    have hthree : 3 ≤ (p ∩ q).card := by simpa [hvw, hvi, hwi] using card_le_card sub
    omega

/-- A sparse support of mass 30576 consists of exactly eleven four-edges and high edges. -/
theorem eleven (z : Near) : z.F.card = 11 := by
  have hlo := z.manyFour
  by_contra bad
  obtain ⟨hf,a,b,hne,hg,ha,hb⟩ := z.two_quints_of_many (by omega)
  exact z.two_quints_impossible hf hne hg ha hb

end Mills018.Threshold.Near
