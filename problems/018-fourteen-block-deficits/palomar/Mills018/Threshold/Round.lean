module

public import Mills018.Threshold.Base
public import Mills017.Classification

@[expose] public section
open Finset L14
namespace Mills018.Threshold

private def deg (t : Finset Edge) (i : Fin 14) := (t.filter (i ∈ ·)).card

private theorem countInc (t : Finset Edge) (p : Edge) :
    ∑ i ∈ p, deg t i = ∑ q ∈ t, (p ∩ q).card := by
  have h := sumLoadsOn t (fun _ => (1:ℝ)) p
  simp only [load, ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

/-- Reweight the incidence profile to exact equality and invoke the published
uniqueness theorem. The original sparse weights need not equal these weights. -/
theorem rounded_copy (z : Near) (g b : Finset Edge) (o : Edge)
    (partition : g ∪ b = z.F) (dis : Disjoint g b)
    (gc : g.card = 9) (bc : b.card = 2) (hc : z.G.card = 3) (oc : o.card = 3)
    (onone : ∀ i ∈ o, ∀ q ∈ z.G, i ∉ q)
    (off : ∀ i, i ∉ o → ∃ q ∈ z.G, i ∈ q)
    (five : ∀ i ∈ o, z.degree i = 5)
    (bad : ∀ q ∈ b, o ⊆ q)
    (goodO : ∀ p ∈ g, (p ∩ o).card = 1)
    (clean : ∀ p ∈ g, ∀ q ∈ z.s, q ≠ p → (p ∩ q).card = 1) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ z.s := by
  classical
  have gf : g ⊆ z.F := partition ▸ subset_union_left
  have bf : b ⊆ z.F := partition ▸ subset_union_right
  have goodH (p) (hp : p ∈ g) (q) (hq : q ∈ z.G) : (p ∩ q).card = 1 :=
    clean p hp q (z.highSubset hq) (fun eq => disjoint_left.mp z.disjointFG (gf hp) (eq ▸ hq))
  have outside (i) (hi : i ∈ o) : deg b i = 2 ∧ deg g i = 3 ∧ deg z.G i = 0 := by
    have hb : b.filter (i ∈ ·) = b := filter_eq_self.mpr fun q hq => bad q hq hi
    have hh : z.G.filter (i ∈ ·) = ∅ := filter_eq_empty_iff.mpr (fun q hq => onone i hi q hq)
    have d := five i hi
    unfold Near.degree at d
    rw [← partition,filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),hb,bc] at d
    unfold deg
    rw [hb,bc,hh,card_empty]
    omega
  have badTip (i) (hi : i ∉ o) : deg b i ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hpi⟩ := mem_filter.mp hp
    obtain ⟨hq,hqi⟩ := mem_filter.mp hq
    have eq (p) (hp : p ∈ b) (hpi : i ∈ p) : insert i o = p := by
      apply eq_of_subset_of_card_le (insert_subset hpi (bad p hp))
      rw [card_insert_of_notMem hi,oc,(z.mem_F.mp (bf hp)).2]
    exact (eq p hp hpi).symm.trans (eq q hq hqi)
  have fan (i) (hi : i ∉ o) : deg g i ≤ 3 := by
    let t := g.filter (i ∈ ·)
    have hsum := countInc t o
    have h1 (q) (hq : q ∈ t) : (o ∩ q).card = 1 := by
      rw [inter_comm]; exact goodO q (mem_filter.mp hq).1
    rw [sum_congr rfl h1] at hsum
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    have upper (j) (hj : j ∈ o) : deg t j ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨hp,hjp⟩ := mem_filter.mp hp
      obtain ⟨hq,hjq⟩ := mem_filter.mp hq
      obtain ⟨hp,hip⟩ := mem_filter.mp hp
      obtain ⟨hq,hiq⟩ := mem_filter.mp hq
      by_contra hne
      have sub : ({i,j}:Edge) ⊆ p ∩ q := by simp [insert_subset_iff,hip,hjp,hiq,hjq]
      have h := card_le_card sub
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      simp [hij,clean p hp q (z.fourSubset (gf hq)) (Ne.symm hne)] at h
    have ub := sum_le_sum upper
    change t.card ≤ 3
    simpa [hsum,oc] using ub
  have highAt (p) (hp : p ∈ g) (i) (hip : i ∈ p) (hi : i ∉ o) : deg z.G i = 1 := by
    let rest := p \ o
    have sz : rest.card = 3 := by
      have h := card_sdiff_add_card_inter p o
      rw [goodO p hp,(z.mem_F.mp (gf hp)).2] at h
      change (p \ o).card = 3
      omega
    have once (q) (hq : q ∈ z.G) : (rest ∩ q).card = 1 := by
      have eq : rest ∩ q = p ∩ q := by
        ext j; simp only [rest,mem_inter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun hj => onone j hj q hq h.2⟩,h.2⟩⟩
      rw [eq,goodH p hp q hq]
    have positive (j) (hj : j ∈ rest) : 1 ≤ deg z.G j := by
      obtain ⟨q,hq,hj⟩ := off j (mem_sdiff.mp hj).2
      exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hj⟩⟩
    have eq := countInc z.G rest
    rw [sum_congr rfl once] at eq
    simp [hc] at eq
    have point : i ∈ rest := mem_sdiff.mpr ⟨hip,hi⟩
    have bound : (∑ j ∈ rest.erase i, (1:ℕ)) ≤ ∑ j ∈ rest.erase i, deg z.G j :=
      sum_le_sum fun j hj => positive j (mem_erase.mp hj).2
    simp only [sum_const,smul_eq_mul,mul_one] at bound
    rw [card_erase_of_mem point,sz] at bound
    have := sum_erase_add rest (deg z.G) point
    have := positive i point
    omega
  have weights (i : Fin 14) : 5*deg g i + 3*deg b i + 6*deg z.G i ≤ 21 := by
    by_cases hi : i ∈ o
    · obtain ⟨hb,hg,hh⟩ := outside i hi
      omega
    have bh := badTip i hi
    have gh := fan i hi
    have hh : deg z.G i ≤ 3 := (card_le_card (filter_subset _ _)).trans hc.le
    by_cases zero : deg g i = 0
    · omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (g.filter (i ∈ ·)).card by change 0 < deg g i; omega)
    obtain ⟨hp,hip⟩ := mem_filter.mp hp
    have one := highAt p hp i hip hi
    have bz : deg b i = 0 := by
      by_contra hne
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (b.filter (i ∈ ·)).card by change 0 < deg b i; omega)
      obtain ⟨hq,hiq⟩ := mem_filter.mp hq
      have sub : insert i (p ∩ o) ⊆ p ∩ q := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact mem_inter.mpr ⟨hip,hiq⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hu).1,bad q hq (mem_inter.mp hu).2⟩
      have hh' := card_le_card sub
      have missing : i ∉ p ∩ o := fun h => hi (mem_inter.mp h).2
      rw [card_insert_of_notMem missing,goodO p hp,
        clean p hp q (z.fourSubset (bf hq)) (fun eq => disjoint_left.mp dis hp (eq ▸ hq))] at hh'
      omega
    omega
  let m := fun p : Edge => if p ∈ g then (5:ℝ) else if p ∈ b then 3 else 6
  have mg (p) (hp : p ∈ g) : m p = 5 := by simp [m,hp]
  have mb (p) (hp : p ∈ b) : m p = 3 := by
    have hn : p ∉ g := fun h => disjoint_left.mp dis h hp
    simp [m,hp,hn]
  have mh (p) (hp : p ∈ z.G) : m p = 6 := by
    have hn := fun (h : p ∈ z.F) => disjoint_left.mp z.disjointFG h hp
    have ng : p ∉ g := fun h => hn (gf h)
    have nb : p ∉ b := fun h => hn (bf h)
    simp [m,ng,nb]
  have parts (f : Edge → ℝ) :
      (∑ p ∈ g, f p) + (∑ p ∈ b, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
    rw [← sum_union dis,partition,z.sum_parts]
  have mass : (∑ p ∈ z.s, m p) = 69 := by
    rw [← parts, sum_congr rfl mg, sum_congr rfl mb, sum_congr rfl mh]
    norm_num [gc,bc,hc]
  have cap (i) : load z.s m i ≤ 21 := by
    have eval (t : Finset Edge) (a : ℝ) (h : ∀ p ∈ t, m p = a) :
        (∑ p ∈ t, if i ∈ p then m p else 0) = (deg t i : ℝ)*a := by
      rw [← sum_filter]
      calc
        _ = ∑ _p ∈ t.filter (i ∈ ·), a := sum_congr rfl fun p hp => h p (mem_filter.mp hp).1
        _ = _ := by simp [deg]
    rw [load,← parts,eval _ _ mg,eval _ _ mb,eval _ _ mh]
    have hw : (5:ℝ)*deg g i+3*deg b i+6*deg z.G i ≤ 21 := by exact_mod_cast weights i
    linarith
  let w := fun p => (1/21:ℝ)*m p
  have positive (p) (_ : p ∈ z.s) : 0 < w p := by dsimp [w,m]; split_ifs <;> norm_num
  have hcap (i) : load z.s w i ≤ 1 := by
    have eq : load z.s w i = (1/21:ℝ)*load z.s m i := by
      simp only [load,w,mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
    rw [eq]; linarith [cap i]
  have hmass : (∑ p ∈ z.s,w p) = 23/7 := by simp only [w,←mul_sum,mass]; norm_num
  obtain ⟨e,eq,_⟩ := Mills017.barker_unique z.s w z.hi positive hcap hmass
  exact ⟨e,fun p hp => eq ▸ mem_map.mpr ⟨p,hp,rfl⟩⟩

end Mills018.Threshold
