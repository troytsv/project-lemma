module

public import Mills018.Completion.Base27

@[expose] public section

open Finset L14
namespace Mills018.Threshold.End27.Near
namespace Light

variable (z : Near)

def deg (t : Finset Edge) (i : Fin 14) := (t.filter (i ∈ ·)).card

private theorem countInc (t : Finset Edge) (p : Edge) :
    ∑ i ∈ p, deg t i = ∑ q ∈ t, (p ∩ q).card := by
  have h := sumLoadsOn t (fun _ => (1:ℝ)) p
  simp only [load, ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

def outSites : Edge := univ.filter (fun i => deg z.G i = 0)
def tips : Edge := univ.filter (fun i => deg z.G i = 3)
def hits (p : Edge) : ℕ := ∑ q ∈ z.G, (p ∩ q).card

private theorem parts (i : Fin 14) :
    load z.F z.w i + load z.G z.w i = load z.s z.w i :=
  z.sum_parts (fun q => if i ∈ q then z.w q else 0)

private theorem load_cap (i : Fin 14) (t : Finset Edge) (b : ℝ)
    (hb : ∀ q ∈ t, z.w q ≤ b) : load t z.w i ≤ (deg t i : ℝ) * b := by
  rw [load, ← sum_filter]
  calc
    _ ≤ ∑ _q ∈ t.filter (i ∈ ·), b := sum_le_sum fun q hq => hb q (mem_filter.mp hq).1
    _ = _ := by simp [deg]

private theorem high_mass (hf : z.F.card = 11) (hg : z.G.card = 3)
    (quint : ∀ a ∈ z.G, a.card = 5) :
    z.H = 5670 - 4 * z.W ∧ z.D = 1100 - z.W + z.H ∧ z.D ≤ 170 := by
  have hs : z.s.card = 14 := by have := z.card_parts; omega
  have slack : z.S = 0 := by
    rw [← z.sum_slack]
    exact sum_eq_zero fun i _ => by rw [slack,z.tight hs i, sub_self]
  have excess : z.E = z.H := by
    rw [z.excessHigh,H]
    exact sum_congr rfl fun p hp => by norm_num [quint p hp]
  have hD : z.D = 1100 - z.W + z.H := by norm_num [D,hf]
  unfold S at slack
  exact ⟨by linarith,hD,by linarith [z.hW]⟩

private theorem degree_sums (hf : z.F.card = 11) (hg : z.G.card = 3)
    (quint : ∀ a ∈ z.G, a.card = 5) :
    (∑ i, deg z.F i) = 44 ∧ (∑ i, deg z.G i) = 15 := by
  constructor
  · rw [countInc]
    simp only [univ_inter]
    rw [sum_congr rfl (fun p hp => (z.mem_F.mp hp).2)]
    simp [hf]
  · rw [countInc]
    simp only [univ_inter]
    rw [sum_congr rfl quint]
    simp [hg]

/-- A quint lighter than 105 would force 45 incidences on the eleven fours. -/
private theorem heavy (hf : z.F.card = 11) (hg : z.G.card = 3)
    (quint : ∀ a ∈ z.G, a.card = 5) : ∀ c ∈ z.G, 105 ≤ z.w c := by
  intro c hc
  by_contra! small
  have hs : z.s.card = 14 := by have := z.card_parts; omega
  have lower (i : Fin 14) : 5 + (if i ∈ c then 1 else 0) ≤ deg z.F i + 2 * deg z.G i := by
    have lo : load z.F z.w i + load z.G z.w i = 405 := (parts z i).trans (z.tight hs i)
    have lf := load_cap z i z.F 100 z.weightFour
    have lg := load_cap z i z.G (705/4) (fun q hq => z.weightFive q hq (quint q hq))
    by_cases hic : i ∈ c
    · let t := z.G.filter (i ∈ ·)
      have hi : c ∈ t := mem_filter.mpr ⟨hc,hic⟩
      have bound : load z.G z.w i + (705/4 - z.w c) ≤ (deg z.G i : ℝ) * (705/4) := by
        rw [load, ← sum_filter]
        change (∑ p ∈ t, z.w p) + _ ≤ (t.card : ℝ) * _
        have top : (∑ p ∈ t.erase c, z.w p) ≤ ∑ _p ∈ t.erase c, (705/4 : ℝ) :=
          sum_le_sum fun p hp => by
            have hpG := (mem_filter.mp (mem_of_mem_erase hp : p ∈ t)).1
            exact z.weightFive p hpG (quint p hpG)
        have left := sum_erase_add t z.w hi
        have right := sum_erase_add t (fun _ => (705/4:ℝ)) hi
        rw [sum_const (s := t),nsmul_eq_mul] at right
        linarith
      rw [ite_eq_left hic]
      by_contra! fail
      have v : (deg z.F i : ℝ) + 2 * deg z.G i ≤ 5 := by
        exact_mod_cast (show deg z.F i + 2 * deg z.G i ≤ 5 by omega)
      have w : (1 : ℝ) ≤ deg z.G i := by
        exact_mod_cast (show 1 ≤ deg z.G i from card_pos.mpr ⟨c,hi⟩)
      linarith
    · rw [ite_eq_right hic]
      by_contra! fail
      have v : (deg z.F i : ℝ) + 2 * deg z.G i ≤ 4 := by
        exact_mod_cast (show deg z.F i + 2 * deg z.G i ≤ 4 by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (deg z.G i)]
  obtain ⟨sf,sg⟩ := degree_sums z hf hg quint
  have total := sum_le_sum (s := (univ : Edge)) (fun i _ => lower i)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_id, sf, sg, filter_mem_eq_inter, univ_inter, quint c hc] at total
  omega

private theorem floors (hG : z.G.card = 3) (quints : ∀ q ∈ z.G, q.card = 5)
    (hm : ∀ q ∈ z.G, 105 ≤ z.w q) (hH : z.s.card = 14) (i : Fin 14) :
    4 + (if deg z.G i = 0 then 1 else 0) ≤ deg z.F i + deg z.G i := by
  have lo : 405 ≤ load z.F z.w i + load z.G z.w i := by
    rw [parts]
    exact (z.tight hH i).ge
  have lf := load_cap z i z.F 100 z.weightFour
  have lg := load_cap z i z.G (705/4) (fun q hq => z.weightFive q hq (quints q hq))
  have le3 : deg z.G i ≤ 3 := (card_filter_le _ _).trans hG.le
  have pos : 0 < deg z.F i := z.fourAtVertex i
  interval_cases h : deg z.G i
  · have ge : 5 ≤ deg z.F i := by
      by_contra! fail
      have t : (deg z.F i : ℝ) ≤ 4 := by exact_mod_cast (show deg z.F i ≤ 4 by omega)
      norm_num at lg
      linarith
    simp; omega
  · have ge : 3 ≤ deg z.F i := by
      by_contra! fail
      have t : (deg z.F i : ℝ) ≤ 2 := by exact_mod_cast (show deg z.F i ≤ 2 by omega)
      norm_num at lg
      linarith
    simp; omega
  · have missing : ¬z.G ⊆ z.G.filter (i ∈ ·) := fun sub => by
      have t : z.G.card ≤ deg z.G i := card_le_card sub
      omega
    obtain ⟨q,hq,hno⟩ := not_subset.mp missing
    have sub : z.G.filter (i ∈ ·) ⊆ z.G.erase q := fun a ha =>
      mem_erase.mpr ⟨fun he => hno (he ▸ ha), (mem_filter.mp ha).1⟩
    have lg' : load z.G z.w i + z.w q ≤ z.H := by
      rw [load, ← sum_filter, H, ← sum_erase_add z.G z.w hq]
      exact add_le_add_left (sum_le_sum_of_subset_of_nonneg sub
        (fun a ha _ => (z.hw a (z.highSubset (mem_of_mem_erase ha))).le)) _
    have ge : 2 ≤ deg z.F i := by
      by_contra! fail
      have t : (deg z.F i : ℝ) ≤ 1 := by exact_mod_cast (show deg z.F i ≤ 1 by omega)
      linarith [hm q hq,z.high_le_excess,z.excess_le]
    simp; omega
  · simp; omega

private theorem mixed :
    (∑ i, deg z.G i * deg z.F i) = ∑ p ∈ z.F, hits z p := by
  calc
    _ = ∑ i, ∑ p ∈ z.F, if i ∈ p then deg z.G i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter, countInc, hits]

private theorem max_five (hD : z.D ≤ 170) (i : Fin 14) : deg z.F i ≤ 5 := by
  have bound : load z.F z.deficit i ≤ z.D := by
    rw [load, ← sum_filter, ← z.sum_deficit]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => z.deficitNonneg q hq
  by_contra! fail
  have bad : (6 : ℝ) ≤ z.degree i := by
    change 5 < z.degree i at fail
    exact_mod_cast (show 6 ≤ z.degree i by omega)
  linarith [z.lowCap i, z.deficitAt i]

/-- Charge the full mixed incidence sum, including any surplus over the
degree floors. Equality at an outsider uses the bound of five fours. -/
private theorem count (hF : z.F.card = 11) (hG : z.G.card = 3) (quints : ∀ q ∈ z.G, q.card = 5)
    (hm : ∀ q ∈ z.G, 105 ≤ z.w q) (hs : z.s.card = 14) (hD : z.D ≤ 170) :
    (outSites z).card ≤ 3 ∧ 2 * (tips z).card ≤ 1 + (outSites z).card ∧
    46 ≤ (∑ p ∈ z.F, hits z p) + 3 * (outSites z).card + 2 * (tips z).card := by
  obtain ⟨sf,sg⟩ := degree_sums z hF hG quints
  have v := floors z hG quints hm hs
  have a := sum_le_sum (s := (univ : Edge)) (fun i _ => v i)
  have aux (i : Fin 14) : 1 + 2 * (if deg z.G i = 3 then 1 else 0) ≤
      deg z.G i + (if deg z.G i = 0 then 1 else 0) ∧
      deg z.F i + 2 * deg z.G i ≤ deg z.G i * deg z.F i + 2 +
        3 * (if deg z.G i = 0 then 1 else 0) + 2 * (if deg z.G i = 3 then 1 else 0) := by
    have le3 : deg z.G i ≤ 3 := (card_filter_le _ _).trans hG.le
    have base := v i
    have hf := max_five z hD i
    interval_cases h : deg z.G i <;> norm_num at base ⊢ <;> omega
  have b := sum_le_sum (s := (univ : Edge)) (fun i _ => (aux i).1)
  have c := sum_le_sum (s := (univ : Edge)) (fun i _ => (aux i).2)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_id, sf, sg, mixed] at a b c
  unfold outSites tips
  omega

/-- With three outsiders the degree floors are exact. The four-degree
sum on any four is at least fourteen, so each extra hit requires at
least two outsiders on that four. -/
private theorem hit_bounds (hf : z.F.card = 11) (hg : z.G.card = 3)
    (quint : ∀ q ∈ z.G, q.card = 5) (hm : ∀ q ∈ z.G, 105 ≤ z.w q)
    (hs : z.s.card = 14) (ho : (outSites z).card = 3) (p : Edge) (hp : p ∈ z.F) :
    3 ≤ hits z p ∧ hits z p ≤ 2 + (outSites z ∩ p).card := by
  obtain ⟨sf,sg⟩ := degree_sums z hf hg quint
  have v := floors z hg quint hm hs
  have bound (i : Fin 14) (_ : i ∈ p) :
      deg z.F i + deg z.G i ≤ 4 + (if deg z.G i = 0 then 1 else 0) := by
    by_contra! strict
    have lt := sum_lt_sum (s := (univ : Edge)) (fun j _ => v j) ⟨i,mem_univ i,strict⟩
    simp only [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.cast_id,sf,sg] at lt
    unfold outSites at ho
    omega
  have hi := sum_le_sum bound
  have lo : z.F.card + 3 ≤ ∑ i ∈ p, deg z.F i := by
    change z.F.card + 3 ≤ ∑ i ∈ p, z.degree i
    exact_mod_cast z.sumDegreesOnFour p hp
  have eq : p.filter (fun i => deg z.G i = 0) = outSites z ∩ p := by
    ext i
    simp [outSites,and_comm]
  have e : (∑ i ∈ p, deg z.G i) = hits z p := countInc z.G p
  simp only [sum_add_distrib,sum_boole,sum_const,smul_eq_mul,Nat.cast_id,eq,e,(z.mem_F.mp hp).2] at hi
  have low (q) (hq : q ∈ z.G) : 1 ≤ (p ∩ q).card :=
    card_pos.mpr (z.hi p (z.fourSubset hp) q (z.highSubset hq))
  refine ⟨?_,by omega⟩
  simpa [hits,hg] using sum_le_sum low

/-- Each excess quint intersection costs at least 105/3 units of deficit. -/
private theorem cost (hG : z.G.card = 3) (hm : ∀ q ∈ z.G, 105 ≤ z.w q)
    (t : Finset Edge) (ht : t ⊆ z.F) :
    35 * ((∑ p ∈ t, hits z p : ℕ) : ℝ) ≤
      (∑ p ∈ t, z.deficit p) + 105 * (t.card : ℝ) := by
  have single (p) (hp : p ∈ t) : 35 * (hits z p : ℝ) ≤ z.deficit p + 105 := by
    have pf := ht hp
    let g := fun q : Edge => (((p ∩ q).card : ℝ) - 1) * z.w q
    have pos (q) (hq : q ∈ z.s) : (1 : ℝ) ≤ (p ∩ q).card := by
      exact_mod_cast card_pos.mpr (z.hi p (z.fourSubset pf) q hq)
    have sub : z.G ⊆ z.s.erase p := fun q hq => mem_erase.mpr
      ⟨fun eq => disjoint_left.mp z.disjointFG pf (eq ▸ hq),z.highSubset hq⟩
    have bound : (∑ q ∈ z.G, (((p ∩ q).card : ℝ) - 1) * 105) ≤ 3 * z.deficit p := calc
      _ ≤ ∑ q ∈ z.G, g q := sum_le_sum fun q hq =>
        mul_le_mul_of_nonneg_left (hm q hq) (sub_nonneg.mpr (pos q (z.highSubset hq)))
      _ ≤ ∑ q ∈ z.s.erase p, g q := sum_le_sum_of_subset_of_nonneg sub fun q hq _ =>
        mul_nonneg (sub_nonneg.mpr (pos q (mem_of_mem_erase hq))) (z.hw q (mem_of_mem_erase hq)).le
      _ ≤ _ := z.overlap p pf
    rw [← sum_mul, sum_sub_distrib] at bound
    norm_num [hG] at bound
    unfold hits
    push_cast
    linarith
  have h := sum_le_sum single
  rw [← mul_sum, sum_add_distrib] at h
  simpa [mul_comm] using h

private theorem outside (i) (hi : i ∈ outSites z) : ∀ q ∈ z.G, i ∉ q := by
  have h : (z.G.filter (i ∈ ·)).card = 0 := (mem_filter.mp hi).2
  intro q hq hmem
  have hiq : q ∈ z.G.filter (i ∈ ·) := mem_filter.mpr ⟨hq,hmem⟩
  exact notMem_empty q (card_eq_zero.mp h ▸ hiq)

private theorem star_bounds (hs : z.s.card = 14) (hD : z.D ≤ 170) (i) (hi : i ∈ outSites z) :
    z.degree i = 5 ∧ load z.F z.deficit i = 95 := by
  have hd := z.star i (outside z i hi)
  have top : z.degree i ≤ 5 := max_five z hD i
  have exactFive : z.degree i = 5 := by omega
  have no : load z.G z.w i = 0 :=
    sum_eq_zero fun q hq => ite_eq_right (outside z i hi q hq)
  have h := z.deficitAt i
  rw [exactFive] at h
  norm_num at h
  exact ⟨exactFive,by linarith [parts z i, z.tight hs i]⟩

/-- A triple site forces a four through every outsider. Its only inside
site is the triple itself, so all three intersections are single. -/
private theorem tip (hG : z.G.card = 3) (hs : z.s.card = 14)
    (he : z.D = 1100 - z.W + z.H) (hD : z.D ≤ 170) (ho : (outSites z).card = 3) {i} (hi : i ∈ tips z) :
    ∃ p ∈ z.F, i ∈ p ∧ outSites z ⊆ p ∧ z.H - 305 ≤ z.deficit p ∧
      hits z p = 3 ∧ p = insert i (outSites z) := by
  obtain ⟨p,hp⟩ := card_pos.mp (z.fourAtVertex i)
  obtain ⟨pf,hip⟩ := mem_filter.mp hp
  have hn : deg z.G i = 3 := (mem_filter.mp hi).2
  have hg : z.G.filter (i ∈ ·) = z.G :=
    eq_of_subset_of_card_le (filter_subset _ _) (show z.G.card ≤ deg z.G i by omega)
  have high : load z.G z.w i = z.H := by rw [load,← sum_filter,hg]; rfl
  have low : z.w p ≤ load z.F z.w i := by
    rw [load, ← sum_filter]
    exact single_le_sum (fun q hq => (z.hw q (z.fourSubset (mem_filter.mp hq).1)).le)
      (mem_filter.mpr ⟨pf,hip⟩)
  have exp : z.H - 305 ≤ z.deficit p := by
    unfold deficit
    linarith [parts z i,z.hc i]
  have full : outSites z ⊆ p := by
    intro x hx
    by_contra miss
    have hb : load z.F z.deficit x + z.deficit p ≤ z.D := by
      rw [load, ← sum_filter, ← z.sum_deficit, ← sum_erase_add z.F z.deficit pf]
      have sub : z.F.filter (x ∈ ·) ⊆ z.F.erase p := fun q hq =>
        mem_erase.mpr ⟨fun eq => miss (eq ▸ (mem_filter.mp hq).2), (mem_filter.mp hq).1⟩
      exact add_le_add_left (sum_le_sum_of_subset_of_nonneg sub
        (fun q hq _ => z.deficitNonneg q (mem_of_mem_erase hq))) _
    linarith [(star_bounds z hs hD x hx).2,z.hW]
  have off : i ∉ outSites z := fun h => by
    have zero : deg z.G i = 0 := (mem_filter.mp h).2
    omega
  have he : p = insert i (outSites z) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hip full)
    rw [card_insert_of_notMem off, ho, (z.mem_F.mp pf).2]
  refine ⟨p,pf,hip,full,exp,?_,he⟩
  have one (q) (hq : q ∈ z.G) : (p ∩ q).card = 1 := by
    have hmem : i ∈ q := (mem_filter.mp (hg.symm ▸ hq : q ∈ z.G.filter (i ∈ ·))).2
    have heq : p ∩ q = {i} := by
      ext x
      rw [he, mem_inter, mem_insert, mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun hx => outside z x hx q hq h.2),
        fun hx => ⟨Or.inl hx,hx.symm ▸ hmem⟩⟩
    rw [heq,card_singleton]
  rw [hits,sum_congr rfl one]
  simp [hG]


private theorem budget (hg : z.G.card = 3) (hm : ∀ q ∈ z.G, 105 ≤ z.w q)
    (t : Finset Edge) (ht : t ⊆ z.F) (k : ℕ)
    (hb : (∑ p ∈ t, z.deficit p) < 35 * ((k : ℝ) + 1)) :
    (∑ p ∈ t, hits z p) ≤ 3 * t.card + k := by
  have bound := cost z hg hm t ht
  by_contra! fail
  have bad : 3 * (t.card : ℝ) + k + 1 ≤ ((∑ p ∈ t, hits z p : ℕ) : ℝ) := by
    exact_mod_cast (show 3 * t.card + k + 1 ≤ ∑ p ∈ t, hits z p by omega)
  linarith

/-- Each extra hit is counted at least twice across the three outsider
stars. First allow at most two extra hits per star. Once a tip is known
the allowance falls to one per star. -/
private theorem sharp (hf : z.F.card = 11) (hs : z.s.card = 14)
    (ho : (outSites z).card = 3) (hD : z.D ≤ 170)
    (hb : ∀ p ∈ z.F, 3 ≤ hits z p ∧ hits z p ≤ 2 + (outSites z ∩ p).card)
    (limit : ℕ) (upper : ∀ i ∈ outSites z, (∑ p ∈ z.F.filter (i ∈ ·), hits z p) ≤ limit) :
    2 * (∑ p ∈ z.F, hits z p) + 45 ≤ 3 * limit + 66 := by
  have pay (p) (hp : p ∈ z.F) : 2 * hits z p + 3 * (outSites z ∩ p).card ≤
      (outSites z ∩ p).card * hits z p + 6 := by
    have b := hb p hp
    have top : (outSites z ∩ p).card ≤ 3 := (card_le_card inter_subset_left).trans ho.le
    interval_cases (outSites z ∩ p).card <;> omega
  have high := sum_le_sum upper
  have eq : (∑ i ∈ outSites z, ∑ p ∈ z.F.filter (i ∈ ·), hits z p) =
      ∑ p ∈ z.F, (outSites z ∩ p).card * hits z p := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [← sum_filter, filter_mem_eq_inter, sum_const,smul_eq_mul]
  rw [eq] at high
  have low := sum_le_sum pay
  have five (i) (hi : i ∈ outSites z) : deg z.F i = 5 := (star_bounds z hs hD i hi).1
  have n := countInc z.F (outSites z)
  rw [sum_congr rfl five] at n
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ho, hf] at low high n
  omega

/-- The extremal two-tip pattern would have to attain mass at least 9315/7.
Here the weight bound on the remaining three fours must retain its W dependence. -/
private theorem two_tips (hg : z.G.card = 3) (hs : z.s.card = 14)
    (eh : z.H = 5670 - 4 * z.W) (ed : z.D = 1100 - z.W + z.H) (hD : z.D ≤ 170)
    (ho : (outSites z).card = 3) (hr : 1 < (tips z).card) : False := by
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp hr
  obtain ⟨x,xf,hax,xfull,dx,_,_⟩ := tip z hg hs ed hD ho ha
  obtain ⟨y,yf,_,yfull,dy,_,yshape⟩ := tip z hg hs ed hD ho hb
  have xy : x ≠ y := by
    intro same
    rw [same,yshape,mem_insert] at hax
    have miss : deg z.G a = 0 := (mem_filter.mp (hax.resolve_left ne)).2
    have on : deg z.G a = 3 := (mem_filter.mp ha).2
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (outSites z).card by omega)
  let t := z.F.filter (j ∈ ·)
  have xt : x ∈ t := mem_filter.mpr ⟨xf,xfull hj⟩
  have yt : y ∈ t.erase x := mem_erase.mpr ⟨xy.symm,mem_filter.mpr ⟨yf,yfull hj⟩⟩
  obtain ⟨cards,ds⟩ := star_bounds z hs hD j hj
  rw [load,← sum_filter] at ds
  change t.card = 5 at cards
  let rest := (t.erase x).erase y
  have n : rest.card = 3 := by
    rw [show rest = (t.erase x).erase y from rfl,card_erase_of_mem yt,card_erase_of_mem xt,cards]
  have lower (p) (hp : p ∈ rest) : (z.W - 1320) / 3 ≤ z.deficit p := by
    have pf : p ∈ z.F := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hp) : p ∈ t)).1
    have cap := edgeCapacity z.s z.w z.W 405 z.hi (fun q hq => (z.hw q hq).le) z.hm z.hc p
      (z.fourSubset pf)
    norm_num [(z.mem_F.mp pf).2] at cap
    unfold deficit
    linarith
  have rc := sum_le_sum lower
  rw [sum_const,nsmul_eq_mul,n] at rc
  norm_num at rc
  change (∑ p ∈ t, z.deficit p) = 95 at ds
  dsimp only [rest] at rc
  linarith [z.htop,sum_erase_add t z.deficit xt,sum_erase_add (t.erase x) z.deficit yt]

end Light

open Light in
/-- Eleven fours and three quints cannot occur at capacity 405 with all
fourteen loads tight and mass in the half-open interval [1320,9315/7). -/
theorem no_three (z : Near) (hf : z.F.card = 11) (hg : z.G.card = 3)
    (quint : ∀ a ∈ z.G, a.card = 5) : False := by
  have hs : z.s.card = 14 := by have := z.card_parts; omega
  obtain ⟨eh,ed,hD⟩ := high_mass z hf hg quint
  have hm := heavy z hf hg quint
  obtain ⟨u,r,mix⟩ := count z hf hg quint hm hs hD
  have gross := budget z hg hm z.F Subset.rfl 4 (by rw [z.sum_deficit]; norm_num; linarith)
  have ho : (outSites z).card = 3 := by omega
  have bounds := hit_bounds z hf hg quint hm hs ho
  have paid := sharp z hf hs ho hD bounds 17 (by
    intro i hi
    obtain ⟨n,d⟩ := star_bounds z hs hD i hi
    rw [load,← sum_filter] at d
    have h := budget z hg hm (z.F.filter (i ∈ ·)) (filter_subset _ _) 2 (by rw [d]; norm_num)
    unfold degree at n
    omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (tips z).card by omega)
  obtain ⟨p,pf,_,full,exp,eq,_⟩ := tip z hg hs ed hD ho hi
  have tighter := sharp z hf hs ho hD bounds 16 (by
    intro j hj
    let t := z.F.filter (j ∈ ·)
    have pt : p ∈ t := mem_filter.mpr ⟨pf,full hj⟩
    have sub : t ⊆ z.F := filter_subset _ _
    obtain ⟨n,d⟩ := star_bounds z hs hD j hj
    rw [load,← sum_filter] at d
    change t.card = 5 at n
    change (∑ a ∈ t, z.deficit a) = 95 at d
    have rem := budget z hg hm (t.erase p) ((erase_subset _ _).trans sub) 1 (by
      norm_num
      linarith [sum_erase_add t z.deficit pt,z.htop])
    have all := sum_erase_add t (hits z) pt
    rw [card_erase_of_mem pt] at rem
    change (∑ a ∈ t, hits z a) ≤ 16
    omega)
  exact two_tips z hg hs eh ed hD ho (by omega)


end Mills018.Threshold.End27.Near
