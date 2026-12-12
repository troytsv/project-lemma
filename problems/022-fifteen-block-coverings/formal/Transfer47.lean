import Result15
open Finset
namespace Stars15.Envelope
open Stars15.Inverse

/- Adapted from Mills018.Completion.Tight27. The objective counts original types on fifteen labels. -/
private def Intersecting (s : Family) := ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
private noncomputable def spot (s : Family) (w : Edge → ℝ) (x : Site) :=
  ∑ p ∈ s, if x ∈ p then w p else 0

/- The elimination step follows L14.Sparse. The objective counts original
patterns only. Artificial singleton columns fill unused block capacity. -/
private theorem sum_star (s : Finset Edge) (w : Edge → ℝ) (i : Fin 15) :
    spot s w i = ∑ p ∈ s.filter (fun p => i ∈ p), w p := by
  simp only [spot, sum_filter]

private theorem direction (credit : Finset Edge) (s : Finset Edge) (hlarge : 15 < s.card) :
    ∃ d : Edge → ℝ, (∃ p ∈ s, d p ≠ 0) ∧ (∀ i, spot s d i = 0) ∧
      (∑ p ∈ s.filter (· ∈ credit), d p) ≤ 0 := by
  classical
  let incidence (p : Edge) (i : Fin 15) : ℝ := if i ∈ p then 1 else 0
  have dependent : ¬ LinearIndepOn ℝ incidence (s : Set Edge) := by
    intro independent
    change LinearIndependent ℝ (fun p : s => incidence p) at independent
    exact (not_le_of_gt hlarge) (by simpa [Module.finrank_pi] using
      independent.fintype_card_le_finrank)
  rw [linearIndepOn_finset_iff] at dependent
  push Not at dependent
  obtain ⟨d, hzero, p, hp, hdp⟩ := dependent
  have hload (i : Fin 15) : spot s d i = 0 := by
    have hcoord := congrFun hzero i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidence,
      mul_ite, mul_one, mul_zero, Pi.zero_apply, spot] using hcoord
  by_cases hsum : (∑ p ∈ s.filter (· ∈ credit), d p) ≤ 0
  · exact ⟨d, ⟨p, hp, hdp⟩, hload, hsum⟩
  · refine ⟨fun p => -d p, ⟨p, hp, neg_ne_zero.mpr hdp⟩, ?_, ?_⟩
    · intro i
      rw [sum_star, sum_neg_distrib, ← sum_star s d i, hload i, neg_zero]
    · rw [sum_neg_distrib]
      exact neg_nonpos.mpr (le_of_lt (lt_of_not_ge hsum))

/-- Shrink a positive support to at most fifteen members without losing credited mass or changing loads. -/
private theorem reduce_scored (credit : Finset Edge) (s : Finset Edge) (w : Edge → ℝ)
    (hn : ∀ p ∈ s, p.Nonempty) (hw : ∀ p ∈ s, 0 < w p) :
    ∃ (t : Finset Edge) (v : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s.filter (· ∈ credit), w p) ≤ (∑ p ∈ t.filter (· ∈ credit), v p) ∧
      ∀ i, spot t v i = spot s w i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih
  by_cases hs : s.card ≤ 15
  · exact ⟨s, w, Subset.rfl, hs, hw, le_rfl, fun _ => rfl⟩
  obtain ⟨d, hd, hdload, hdsum⟩ := direction credit s (lt_of_not_ge hs)
  let decreasing := s.filter (fun p => 0 < d p)
  have hdecreasing : decreasing.Nonempty := by
    by_contra h
    obtain ⟨p, hp, hdp⟩ := hd
    obtain ⟨i, hi⟩ := hn p hp
    have nonpos (q : Edge) (hq : q ∈ s) : d q ≤ 0 := by
      apply le_of_not_gt
      intro hdq
      exact h ⟨q, mem_filter.mpr ⟨hq, hdq⟩⟩
    have negative : spot s d i < 0 := calc
      _ < ∑ q ∈ s, (0 : ℝ) := by
        apply sum_lt_sum
        · intro q hq
          by_cases hqi : i ∈ q
          · simp [hqi, nonpos q hq]
          · simp [hqi]
        · exact ⟨p, hp, by simpa [hi] using lt_of_le_of_ne (nonpos p hp) hdp⟩
      _ = 0 := by simp
    exact (ne_of_lt negative) (hdload i)
  obtain ⟨p, hp, smallest⟩ := exists_min_image decreasing (fun q => w q / d q) hdecreasing
  obtain ⟨hps, hpd⟩ := mem_filter.mp hp
  let step := w p / d p
  have hstep : 0 < step := div_pos (hw p hps) hpd
  let v (q : Edge) := w q - step * d q
  have hv (q : Edge) (hq : q ∈ s) : 0 ≤ v q := by
    apply sub_nonneg.mpr
    by_cases hqd : 0 < d q
    · exact (le_div_iff₀ hqd).mp (smallest q (mem_filter.mpr ⟨hq, hqd⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hstep.le (le_of_not_gt hqd)).trans (hw q hq).le
  have hvp : v p = 0 := by
    simp [v, step, div_mul_cancel₀ _ (ne_of_gt hpd)]
  let t := s.filter (fun q => 0 < v q)
  have ht : t ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).2
    ⟨p, hps, by simp [hvp]⟩
  have eraseZeros (f : Edge → ℝ) (hf : ∀ q ∈ s, v q = 0 → f q = 0) :
      (∑ q ∈ t, f q) = ∑ q ∈ s, f q := by
    apply sum_subset (filter_subset _ _)
    intro q hq hqt
    have hnonpos : v q ≤ 0 := le_of_not_gt fun hpos => hqt (mem_filter.mpr ⟨hq, hpos⟩)
    exact hf q hq (le_antisymm hnonpos (hv q hq))
  have mass : (∑ q ∈ s.filter (· ∈ credit), w q) ≤ ∑ q ∈ t.filter (· ∈ credit), v q := by
    have same : (∑ q ∈ t.filter (· ∈ credit), v q) = ∑ q ∈ s.filter (· ∈ credit), v q := by
      conv_lhs => rw [sum_filter]
      conv_rhs => rw [sum_filter]
      exact eraseZeros (fun q => if q ∈ credit then v q else 0) (fun q _ h => by simp [h])
    rw [same]
    simp only [v, sum_sub_distrib, ← mul_sum]
    linarith [mul_nonpos_of_nonneg_of_nonpos hstep.le hdsum]
  have loads (i : Fin 15) : spot t v i = spot s w i := calc
    _ = spot s v i := eraseZeros _ (fun q _ hq => by simp [hq])
    _ = _ := by
      simp only [sum_star, v, sum_sub_distrib, ← mul_sum]
      rw [← sum_star s d i, hdload i, mul_zero, sub_zero]
  obtain ⟨u, z, hus, hu, hz, hmass, hloads⟩ :=
    ih t ht v (fun q hq => hn q (ht.subset hq)) (fun q hq => (mem_filter.mp hq).2)
  exact ⟨u, z, hus.trans ht.subset, hu, hz, mass.trans hmass, fun i => (hloads i).trans (loads i)⟩


/-- A distribution can be replaced on a subset without losing mass.
If all fifteen places are used, every spot is tight. -/
private theorem tight_sparse {C : ℝ} (s : Finset Edge) (w : Edge → ℝ) (hi : Intersecting s)
    (hw : ∀ p ∈ s, 0 < w p) (hm : C < ∑ p ∈ s, w p) (hc : ∀ i, spot s w i ≤ C) :
    ∃ (t : Finset Edge) (v : Edge → ℝ), t ⊆ s ∧ t.card ≤ 15 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s, w p) ≤ (∑ p ∈ t, v p) ∧
      (∀ i, spot t v i ≤ C) ∧ (t.card = 15 → ∀ i, spot t v i = C) := by
  classical
  have noSingle (i : Fin 15) : ({i} : Edge) ∉ s := by
    intro h
    have full : spot s w i = ∑ p ∈ s, w p := by
      apply sum_congr rfl
      intro p hp
      have on : i ∈ p := by
        obtain ⟨x,hx⟩ := hi {i} h p hp
        obtain ⟨he,hxp⟩ := mem_inter.mp hx
        exact mem_singleton.mp he ▸ hxp
      exact ite_eq_left on
    linarith [hc i]
  let extra : Finset Edge := univ.filter (fun p => ∃ i, p = {i} ∧ spot s w i < C)
  have mem {p} : p ∈ extra ↔ ∃ i, p = {i} ∧ spot s w i < C := by simp [extra]
  have dis : Disjoint s extra := by
    apply disjoint_left.mpr
    intro p hp he
    obtain ⟨i,rfl,_⟩ := mem.mp he
    exact noSingle i hp
  let u := s ∪ extra
  let a (p : Edge) := if p ∈ s then w p else ∑ i ∈ p, (C - spot s w i)
  have on (p) (hp : p ∈ s) : a p = w p := ite_eq_left hp
  have unit (i : Fin 15) : a {i} = C - spot s w i := by simp [a,noSingle]
  have pos (p) (hp : p ∈ u) : p.Nonempty ∧ 0 < a p := by
    rcases mem_union.mp hp with h | h
    · exact ⟨by simpa using hi p h p h, by rw [on p h]; exact hw p h⟩
    obtain ⟨i,rfl,h⟩ := mem.mp h
    exact ⟨singleton_nonempty i,by rw [unit]; linarith⟩
  have filled (i) : spot u a i = C := by
    have h : (∑ p ∈ s, if i ∈ p then a p else 0) = spot s w i := by
      apply sum_congr rfl
      intro p hp
      rw [on p hp]
    rw [spot,show u = s ∪ extra from rfl,sum_union dis,h]
    have other (p : Edge) (hp : p ∈ extra) (ne : p ≠ {i}) : (if i ∈ p then a p else 0) = 0 := by
      apply ite_eq_right
      obtain ⟨j,rfl,_⟩ := mem.mp hp
      intro hj
      exact ne (by rw [mem_singleton.mp hj])
    by_cases small : spot s w i < C
    · rw [sum_eq_single_of_mem {i} (mem.mpr ⟨i,rfl,small⟩) other, ite_eq_left (mem_singleton_self i),unit]
      ring
    have absent : ({i} : Edge) ∉ extra := by simpa [extra] using small
    rw [sum_eq_zero (fun p hp => other p hp (fun eq => absent (eq ▸ hp)))]
    linarith [hc i]
  obtain ⟨t,v,_,size,hv,more,same⟩ := reduce_scored s u a
    (fun p hp => (pos p hp).1) (fun p hp => (pos p hp).2)
  have old : u.filter (· ∈ s) = s := by ext p; simp [u]
  rw [old,sum_congr rfl on] at more
  let r := t.filter (· ∈ s)
  have sub : r ⊆ t := filter_subset _ _
  refine ⟨r,v,fun p hp => (mem_filter.mp hp).2,(card_le_card sub).trans size,
    fun p hp => hv p (sub hp),more,?_,?_⟩
  · intro i
    rw [← filled i,← same i]
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    split_ifs <;> first | exact le_rfl | exact (hv p hp).le
  · intro h i
    rw [eq_of_subset_of_card_le sub (size.trans h.ge),same i,filled i]



def Nine (s : Family) : Prop :=
  ∃ t : Family, t ⊆ s ∧ t.card = 9 ∧ (∀ p ∈ t, p.card = 4) ∧
    ∀ p ∈ t, ∀ q ∈ t, p ≠ q → (p ∩ q).card = 1

def OriginalRule : Prop :=
  ∀ (s : Family) (w : Edge → ℝ), (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ p ∈ s, 0 < w p) → (∀ x : Site, load s w x ≤ 93/4) →
    78 ≤ ∑ p ∈ s, w p → Nine s → (s.filter fun p => p.card = 4).card ≤ 9

def SparseRule : Prop :=
  ∀ (s : Family) (w : Edge → ℝ), (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ p ∈ s, 0 < w p) → (∀ x : Site, load s w x ≤ 93/4) →
    78 ≤ ∑ p ∈ s, w p → s.card ≤ 15 →
    (s.card = 15 → ∀ x : Site, load s w x = 93/4) → Nine s

theorem lift (raw : OriginalRule) (red : SparseRule)
    (s : Family) (w : Edge → ℝ) (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ p ∈ s, 0 < w p) (cap : ∀ x : Site, load s w x ≤ 93/4)
    (mass : 78 ≤ ∑ p ∈ s, w p) : (s.filter fun p => p.card = 4).card ≤ 9 := by
  have eq (t : Family) (a : Edge → ℝ) (x : Site) : load t a x = spot t a x := by
    simp only [load,star,spot,sum_filter]
  obtain ⟨t,v,sub,size,pv,more,hc,tight⟩ :=
    tight_sparse (C:=93/4) s w hi pos (by linarith) (fun i => (eq s w i).ge.trans (cap i))
  obtain ⟨u,us,c,d,lin⟩ := red t v (fun p hp q hq => hi p (sub hp) q (sub hq))
    pv (fun i => (eq t v i).le.trans (hc i)) (mass.trans more) size
    (fun h i => (eq t v i).trans (tight h i))
  exact raw s w hi pos cap mass ⟨u,us.trans sub,c,d,lin⟩

/-- One density estimate suffices for all capacities from 27 onward. -/
theorem threshold_ratio (k v : ℕ) (hk : 27 ≤ k) (beyond : target k < v) :
    104*k ≤ 31*v := by
  have close : 27*k ≤ 8*target k + 13 := by unfold target; omega
  by_cases late : 31 ≤ k
  · omega
  unfold target at beyond
  interval_cases k <;> norm_num at beyond ⊢ <;> omega

theorem maximum_if (raw : OriginalRule) (red : SparseRule) (k : ℕ) (hk : 27 ≤ k) :
    IsGreatest {v : ℕ | ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} (target k) := by
  refine ⟨build k hk,?_⟩
  rintro v ⟨B,cap,cover⟩
  by_contra! small
  have kv := threshold_ratio k v hk small
  have hv : 2 ≤ v := by omega
  obtain ⟨A,n,hi,hc,mass⟩ := physical v k hv B cap cover
  let T := A.filter (fun p => 0 < n p)
  have sub : T ⊆ A := filter_subset _ _
  have same : ∑ p ∈ T, n p = v := by
    rw [← mass]
    apply sum_subset sub
    intro p hp out
    exact Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨hp,h⟩)
  have tc (x : Site) : ∑ p ∈ T with x ∈ p, n p ≤ k :=
    (sum_le_sum_of_subset (filter_subset_filter _ sub)).trans (hc x)
  have kk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let w (p : Edge) : ℝ := 93/4*(n p : ℝ)/k
  have wt (U : Family) : ∑ p ∈ U, w p = 93/4*((∑ p ∈ U, n p) : ℝ)/k := by
    simp only [w,← sum_div,← mul_sum,← Nat.cast_sum]
  have lo : 78 ≤ ∑ p ∈ T, w p := by
    rw [wt,← Nat.cast_sum,same,le_div_iff₀ kk]
    have a : 104*(k : ℝ) ≤ 31*v := by exact_mod_cast kv
    linarith
  have inter : ∀ p ∈ T, ∀ q ∈ T, (p ∩ q).Nonempty :=
    fun p hp q hq => hi p (sub hp) q (sub hq)
  have few := lift raw red T w inter (by
    intro p hp
    have hn : 0 < n p := (mem_filter.mp hp).2
    unfold w
    positivity) (by
    intro x
    rw [load,wt,div_le_iff₀ kk]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast tc x) (by norm_num)) lo
  have r := rank_round T n k inter tc few (by omega)
  rw [same] at r
  exact small.not_ge (rank_to_target k v (by omega) r)

#print axioms lift
#print axioms maximum_if
end Stars15.Envelope
