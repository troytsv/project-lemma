import PentadExterior
import NoSix

namespace Design16.PentadPilot
open Finset
open Design16.FourthOrder (Points block_intersection_le_five)

def exteriorPoints (K : Points) : Points := univ \ K

def holeColumn (K B : Points) : Points := exteriorPoints K \ B

def holeRow (F : Finset Points) (K : Points) (x : Fin 16) : Finset Points :=
  (layer F K 0).filter (fun B => x ∉ B)

theorem exterior_card (K : Points) (hk : K.card = 5) : (exteriorPoints K).card = 11 := by
  simp [exteriorPoints, card_sdiff_of_subset, hk]

theorem throughLayer_eq (F : Finset Points) (K R : Points) (j : ℕ) :
    throughLayer F K R j = (layer F K j).filter (R ⊆ ·) := by
  ext B
  simp only [throughLayer, layer, mem_filter]
  tauto

theorem hole_column_card (F : Finset Points) (K B : Points)
    (sz : ∀ E ∈ F, E.card = 7) (hk : K.card = 5) (hb : B ∈ layer F K 0) :
    (holeColumn K B).card = 4 := by
  obtain ⟨inside, zero⟩ := mem_filter.mp hb
  have disjoint : Disjoint B K := by
    rw [disjoint_iff_inter_eq_empty, inter_comm]
    exact card_eq_zero.mp zero
  have sub : B ⊆ exteriorPoints K := subset_sdiff.mpr ⟨subset_univ _, disjoint⟩
  rw [holeColumn, card_sdiff_of_subset sub, exterior_card K hk, sz B inside]

theorem hole_column_overlap (F : Finset Points) (K B C : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (hb : B ∈ layer F K 0) (hc : C ∈ layer F K 0) (ne : B ≠ C) :
    (holeColumn K B ∩ holeColumn K C).card ≤ 2 := by
  obtain ⟨hbf, bz⟩ := mem_filter.mp hb
  obtain ⟨hcf, cz⟩ := mem_filter.mp hc
  have sub (E : Points) (z : (K ∩ E).card = 0) : E ⊆ exteriorPoints K := by
    apply subset_sdiff.mpr
    refine ⟨subset_univ _, ?_⟩
    rw [disjoint_iff_inter_eq_empty, inter_comm]
    exact card_eq_zero.mp z
  have eq : holeColumn K B ∩ holeColumn K C = exteriorPoints K \ (B ∪ C) := by
    ext x
    simp [holeColumn, not_or, and_left_comm, and_comm, and_assoc]
  have bounds := block_intersection_le_five F B C sz bal hbf hcf ne
  have add := card_union_add_card_inter B C
  rw [sz B hbf, sz C hcf] at add
  rw [eq, card_sdiff_of_subset (union_subset (sub B bz) (sub C cz)), exterior_card K hk]
  omega

theorem hole_row_card (F : Finset Points) (K : Points) (x : Fin 16)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (hx : x ∉ K) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    (holeRow F K x).card = 2 + (throughLayer F K {x} 5).card := by
  classical
  have hzero := (layer_profile F K sz bal hk through).1
  have hsingle :=
    (exterior_singleton_counts F K {x} sz bal hk (by simpa using hx) (by simp) through).1
  have diff : holeRow F K x = layer F K 0 \ throughLayer F K {x} 0 := by
    rw [throughLayer_eq]
    ext B
    simp [holeRow] ; tauto
  have sub : throughLayer F K {x} 0 ⊆ layer F K 0 := by
    rw [throughLayer_eq]
    exact filter_subset _ _
  rw [diff, card_sdiff_of_subset sub, hzero]
  omega

theorem marked_row_overlap (F : Finset Points) (K : Points) (x y : Fin 16)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (hx : x ∉ K) (hy : y ∉ K) (ne : x ≠ y)
    (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (mx : (throughLayer F K {x} 5).card = 1)
    (my : (throughLayer F K {y} 5).card = 1) :
    1 ≤ (holeRow F K x ∩ holeRow F K y).card ∧
    ((throughLayer F K {x,y} 5).Nonempty → 2 ≤ (holeRow F K x ∩ holeRow F K y).card) := by
  classical
  let holes := holeRow F K x ∩ holeRow F K y
  let both := throughLayer F K {x,y} 0
  have hc := hole_row_card F K x sz bal hk hx through
  have hd := hole_row_card F K y sz bal hk hy through
  rw [mx] at hc
  rw [my] at hd
  have hdisj : Disjoint K ({x,y} : Points) := by simp [hx, hy]
  have pair :=
    (exterior_pair_counts F K {x,y} sz bal hk hdisj (card_pair ne) through).1
  have diff : both = layer F K 0 \ (holeRow F K x ∪ holeRow F K y) := by
    dsimp [both]
    rw [throughLayer_eq]
    ext B
    by_cases hB : B ∈ layer F K 0 <;> simp [holeRow, hB, not_or, insert_subset_iff]
  have sub : holeRow F K x ∪ holeRow F K y ⊆ layer F K 0 :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hzero := (layer_profile F K sz bal hk through).1
  have eq : both.card + (holeRow F K x ∪ holeRow F K y).card = 7 := by
    rw [diff, card_sdiff_of_subset sub, ← hzero]
    exact Nat.sub_add_cancel (card_le_card sub)
  have union := card_union_add_card_inter (holeRow F K x) (holeRow F K y)
  change 1 ≤ holes.card ∧ ((throughLayer F K {x,y} 5).Nonempty → 2 ≤ holes.card)
  change (holeRow F K x ∪ holeRow F K y).card + holes.card = _ at union
  change (throughLayer F K {x,y} 3).card + 3 + 3 * (throughLayer F K {x,y} 5).card =
      2 * both.card at pair
  refine ⟨by omega, ?_⟩
  intro present
  have positive := card_pos.mpr present
  omega

/-- Rows 0–5 are the three marked pairs, in pair order. -/
def pairRow (i : Fin 3) (b : Fin 2) : Fin 11 :=
  Fin.castAdd 5 (finProdFinEquiv (i, b))

@[simp] theorem pairRow_val (i : Fin 3) (b : Fin 2) :
    (pairRow i b).val = 2 * i.val + b.val := by
  fin_cases i <;> fin_cases b <;> decide

structure PhysicalLayout (F : Finset Points) (K : Points) where
  point : Fin 11 ≃ ↑(exteriorPoints K)
  zero : Fin 7 ≃ ↑(layer F K 0)
  top : Fin 3 ≃ ↑(layer F K 5)
  pair_mem : ∀ i p, (point p).val ∈ (top i).val ↔ ∃ b, p = pairRow i b

private theorem top_exterior_disjoint (F : Finset Points) (K A B : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (ha : A ∈ layer F K 5) (hb : B ∈ layer F K 5) (ne : A ≠ B) :
    Disjoint (A \ K) (B \ K) := by
  rw [layer_five_eq_through F K hk] at ha hb
  obtain ⟨ha, ka⟩ := mem_filter.mp ha
  obtain ⟨hb, kb⟩ := mem_filter.mp hb
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨xa, xk⟩ := mem_sdiff.mp hxa
  obtain ⟨xb, _⟩ := mem_sdiff.mp hxb
  have bound := block_intersection_le_five F A B sz bal ha hb ne
  have sub : insert x K ⊆ A ∩ B :=
    insert_subset_iff.mpr ⟨mem_inter.mpr ⟨xa, xb⟩, subset_inter ka kb⟩
  have big := card_le_card sub
  rw [card_insert_of_notMem xk, hk] at big
  omega

theorem physical_layout_exists (F : Finset Points) (K : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    Nonempty (PhysicalLayout F K) := by
  classical
  obtain ⟨z, _, _, _, _, t⟩ := layer_profile F K sz bal hk through
  let top : Fin 3 ≃ ↑(layer F K 5) := (Finset.equivFinOfCardEq t).symm
  have topIn (i : Fin 3) : (top i).val ∈ F ∧ K ⊆ (top i).val := by
    let E : Points := (top i).val
    change E ∈ F ∧ K ⊆ E
    have h : E ∈ layer F K 5 := (top i).property
    rw [layer_five_eq_through F K hk] at h
    exact mem_filter.mp h
  have pairSize (i : Fin 3) : ((top i).val \ K).card = 2 := by
    rw [card_sdiff_of_subset (topIn i).2, sz _ (topIn i).1, hk]
  let pick (i : Fin 3) : Fin 2 ≃ ↑((top i).val \ K) :=
    (Finset.equivFinOfCardEq (pairSize i)).symm
  let marked (ib : Fin 3 × Fin 2) : ↑(exteriorPoints K) :=
    ⟨(pick ib.1 ib.2).val, mem_sdiff.mpr
      ⟨mem_univ _, (mem_sdiff.mp (pick ib.1 ib.2).property).2⟩⟩
  have inj : Function.Injective marked := by
    intro a b h
    have pointsEqual := congrArg Subtype.val h
    have first : a.1 = b.1 := by
      by_contra different
      have blocksDifferent : (top a.1).val ≠ (top b.1).val := by
        intro same
        exact different (top.injective (Subtype.ext same))
      have distinct := top_exterior_disjoint F K _ _ sz bal hk
        (top a.1).property (top b.1).property blocksDifferent
      apply (Finset.disjoint_left.mp distinct) (pick a.1 a.2).property
      change (pick a.1 a.2).val ∈ (top b.1).val \ K
      change (pick a.1 a.2).val = (pick b.1 b.2).val at pointsEqual
      rw [pointsEqual]
      exact (pick b.1 b.2).property
    obtain ⟨i, u⟩ := a
    obtain ⟨j, v⟩ := b
    change i = j at first
    subst j
    have uv : u = v := (pick i).injective (Subtype.ext pointsEqual)
    subst v
    rfl
  let middle := Equiv.Set.sumCompl (Set.range marked)
  have markedSize : Fintype.card ↑(Set.range marked) = 6 := by
    rw [← Fintype.card_congr (Equiv.ofInjective marked inj)]
    decide
  have restSize : Fintype.card ↑((Set.range marked)ᶜ) = 5 := by
    have h := Fintype.card_congr middle
    rw [Fintype.card_sum, markedSize, Fintype.card_coe, exterior_card K hk] at h
    omega
  let point : Fin 11 ≃ ↑(exteriorPoints K) :=
    finSumFinEquiv.symm.trans
      (((finProdFinEquiv.symm.trans (Equiv.ofInjective marked inj)).sumCongr
        (Fintype.equivFinOfCardEq restSize).symm).trans middle)
  have pointPair (i : Fin 3) (b : Fin 2) : point (pairRow i b) = marked (i,b) := by
    unfold point pairRow
    rw [← finSumFinEquiv_apply_left]
    simp [middle]
  refine ⟨⟨point, (Finset.equivFinOfCardEq z).symm, top, ?_⟩⟩
  intro i p
  constructor
  · intro hp
    have hExt : (point p).val ∉ K := (mem_sdiff.mp (point p).property).2
    let b := (pick i).symm ⟨(point p).val, mem_sdiff.mpr ⟨hp, hExt⟩⟩
    refine ⟨b, point.injective ?_⟩
    rw [pointPair]
    exact Subtype.ext (congrArg Subtype.val ((pick i).apply_symm_apply
      ⟨(point p).val, mem_sdiff.mpr ⟨hp, hExt⟩⟩)).symm
  · rintro ⟨b, rfl⟩
    rw [pointPair]
    exact (mem_sdiff.mp (pick i b).property).1

def PhysicalLayout.hole (L : PhysicalLayout F K) (p : Fin 11) (c : Fin 7) : Bool :=
  decide ((L.point p).val ∉ (L.zero c).val)

def PhysicalLayout.row (L : PhysicalLayout F K) (p : Fin 11) : Finset (Fin 7) :=
  univ.filter (fun c => L.hole p c = true)

def PhysicalLayout.column (L : PhysicalLayout F K) (c : Fin 7) : Finset (Fin 11) :=
  univ.filter (fun p => L.hole p c = true)

private theorem card_labels {α : Type} [DecidableEq α] {n : ℕ} {S : Finset α}
    (label : Fin n ≃ ↑S) (test : α → Prop) [DecidablePred test] :
    ((univ : Finset (Fin n)).filter (fun i => test (label i).val)).card =
      (S.filter test).card := by
  apply card_bij (fun i _ => (label i).val)
  · intro i hi
    exact mem_filter.mpr ⟨(label i).property, (mem_filter.mp hi).2⟩
  · intro i _ j _ eq
    exact label.injective (Subtype.ext eq)
  · intro x hx
    obtain ⟨hS, htest⟩ := mem_filter.mp hx
    let i := label.symm ⟨x, hS⟩
    have hval : (label i).val = x := congrArg Subtype.val (label.apply_symm_apply ⟨x,hS⟩)
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hval⟩
    simpa [hval] using htest

private theorem pairRow_injective {i k : Fin 3} {b d : Fin 2}
    (h : pairRow i b = pairRow k d) : i = k ∧ b = d := by
  have eq := congrArg Fin.val h
  simp only [pairRow_val] at eq
  constructor
  · apply Fin.ext
    omega
  · apply Fin.ext
    omega

private theorem marked_iff (p : Fin 11) : p.val < 6 ↔ ∃ i b, p = pairRow i b := by
  constructor
  · intro h
    let q : Fin 6 := ⟨p.val, h⟩
    let ib := (@finProdFinEquiv 3 2).symm q
    refine ⟨ib.1, ib.2, ?_⟩
    have eq : finProdFinEquiv (ib.1,ib.2) = q := by
      exact (@finProdFinEquiv 3 2).apply_symm_apply q
    unfold pairRow
    rw [eq]
    rfl
  · rintro ⟨i,b,rfl⟩
    simp only [pairRow_val]
    omega

theorem PhysicalLayout.singleton_top_count (L : PhysicalLayout F K) (p : Fin 11) :
    (throughLayer F K {(L.point p).val} 5).card = if p.val < 6 then 1 else 0 := by
  classical
  rw [throughLayer_eq, ← card_labels L.top]
  by_cases pm : p.val < 6
  · obtain ⟨i,b,eq⟩ := (marked_iff p).mp pm
    have single : (univ.filter (fun j : Fin 3 => {(L.point p).val} ⊆ (L.top j).val)) =
        {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, singleton_subset_iff, L.pair_mem, mem_singleton]
      constructor
      · rintro ⟨c,h⟩
        exact (pairRow_injective (h.symm.trans eq)).1
      · rintro rfl
        exact ⟨b,eq⟩
    rw [single, card_singleton, ite_eq_left pm]
  · have empty : (univ.filter (fun j : Fin 3 => {(L.point p).val} ⊆ (L.top j).val)) =
        ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, singleton_subset_iff, L.pair_mem, notMem_empty,
        iff_false]
      rintro ⟨b,h⟩
      exact pm ((marked_iff p).mpr ⟨j,b,h⟩)
    rw [empty, card_empty, ite_eq_right pm]

theorem PhysicalLayout.row_eq_physical (L : PhysicalLayout F K) (p : Fin 11) :
    (L.row p).card = (holeRow F K (L.point p).val).card := by
  simpa [PhysicalLayout.row, PhysicalLayout.hole, holeRow] using
    card_labels L.zero (fun B => (L.point p).val ∉ B)

theorem PhysicalLayout.row_pair_eq_physical (L : PhysicalLayout F K) (p q : Fin 11) :
    (L.row p ∩ L.row q).card =
      (holeRow F K (L.point p).val ∩ holeRow F K (L.point q).val).card := by
  have le : L.row p ∩ L.row q = univ.filter
      (fun c => (L.point p).val ∉ (L.zero c).val ∧ (L.point q).val ∉ (L.zero c).val) := by
    ext c
    simp [PhysicalLayout.row, PhysicalLayout.hole]
  have re : holeRow F K (L.point p).val ∩ holeRow F K (L.point q).val =
      (layer F K 0).filter (fun B => (L.point p).val ∉ B ∧ (L.point q).val ∉ B) := by
    ext B
    simp [holeRow, and_assoc, and_left_comm]
  rw [le, re]
  exact card_labels L.zero (fun B => (L.point p).val ∉ B ∧ (L.point q).val ∉ B)

theorem PhysicalLayout.column_eq_physical (L : PhysicalLayout F K) (c : Fin 7) :
    (L.column c).card = (holeColumn K (L.zero c).val).card := by
  have eq : holeColumn K (L.zero c).val =
      (exteriorPoints K).filter (fun p => p ∉ (L.zero c).val) := by
    ext x
    simp [holeColumn]
  rw [eq, ← card_labels L.point]
  simp [PhysicalLayout.column, PhysicalLayout.hole]

theorem PhysicalLayout.column_pair_eq_physical (L : PhysicalLayout F K) (c d : Fin 7) :
    (L.column c ∩ L.column d).card =
      (holeColumn K (L.zero c).val ∩ holeColumn K (L.zero d).val).card := by
  have le : L.column c ∩ L.column d = univ.filter
      (fun p => (L.point p).val ∉ (L.zero c).val ∧ (L.point p).val ∉ (L.zero d).val) := by
    ext p
    simp [PhysicalLayout.column, PhysicalLayout.hole]
  have re : holeColumn K (L.zero c).val ∩ holeColumn K (L.zero d).val =
      (exteriorPoints K).filter (fun p => p ∉ (L.zero c).val ∧ p ∉ (L.zero d).val) := by
    ext B
    simp [holeColumn, and_assoc, and_left_comm]
  rw [le, re]
  exact card_labels L.point (fun p => p ∉ (L.zero c).val ∧ p ∉ (L.zero d).val)

theorem PhysicalLayout.row_size (L : PhysicalLayout F K) (p : Fin 11)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    (L.row p).card = if p.val < 6 then 3 else 2 := by
  rw [L.row_eq_physical, hole_row_card F K _ sz bal hk
    (mem_sdiff.mp (L.point p).property).2 through, L.singleton_top_count]
  split <;> decide

theorem PhysicalLayout.column_size (L : PhysicalLayout F K) (c : Fin 7)
    (sz : ∀ E ∈ F, E.card = 7) (hk : K.card = 5) :
    (L.column c).card = 4 := by
  rw [L.column_eq_physical]
  exact hole_column_card F K _ sz hk (L.zero c).property

theorem PhysicalLayout.column_overlap (L : PhysicalLayout F K) (c d : Fin 7)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (ne : c ≠ d) :
    (L.column c ∩ L.column d).card ≤ 2 := by
  rw [L.column_pair_eq_physical]
  exact hole_column_overlap F K _ _ sz bal hk (L.zero c).property (L.zero d).property
    (fun eq => ne (L.zero.injective (Subtype.ext eq)))

theorem PhysicalLayout.row_overlap (L : PhysicalLayout F K) (p q : Fin 11)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (hp : p.val < 6) (hq : q.val < 6) (ne : p ≠ q) :
    1 ≤ (L.row p ∩ L.row q).card ∧
    ((∃ i : Fin 3, (L.point p).val ∈ (L.top i).val ∧ (L.point q).val ∈ (L.top i).val) →
      2 ≤ (L.row p ∩ L.row q).card) := by
  have hx := (mem_sdiff.mp (L.point p).property).2
  have hy := (mem_sdiff.mp (L.point q).property).2
  have np : (L.point p).val ≠ (L.point q).val := fun eq => ne (L.point.injective (Subtype.ext eq))
  have count := marked_row_overlap F K _ _ sz bal hk hx hy np through
    (by rw [L.singleton_top_count, ite_eq_left hp]) (by rw [L.singleton_top_count, ite_eq_left hq])
  rw [L.row_pair_eq_physical]
  refine ⟨count.1, ?_⟩
  rintro ⟨i, hi, hj⟩
  apply count.2
  rw [throughLayer_eq]
  exact ⟨(L.top i).val, mem_filter.mpr ⟨(L.top i).property, by simp [hi, hj, insert_subset_iff]⟩⟩

theorem PhysicalLayout.designated_overlap (L : PhysicalLayout F K) (i : Fin 3)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    2 ≤ (L.row (pairRow i 0) ∩ L.row (pairRow i 1)).card := by
  have marked (b : Fin 2) : (pairRow i b).val < 6 := (marked_iff _).mpr ⟨i,b,rfl⟩
  have ne : pairRow i 0 ≠ pairRow i 1 :=
    fun eq => (by decide : (0 : Fin 2) ≠ 1) (pairRow_injective eq).2
  apply (L.row_overlap _ _ sz bal hk through (marked 0) (marked 1) ne).2
  exact ⟨i, (L.pair_mem i _).mpr ⟨0,rfl⟩, (L.pair_mem i _).mpr ⟨1,rfl⟩⟩

/-- The top-layer incidence of any two exterior rows. -/
theorem PhysicalLayout.top_pair_card (L : PhysicalLayout F K) (p q : Fin 11) :
    (throughLayer F K {(L.point p).val, (L.point q).val} 5).card =
      if ∃ i : Fin 3, (L.point p).val ∈ (L.top i).val ∧ (L.point q).val ∈ (L.top i).val
      then 1 else 0 := by
  classical
  rw [throughLayer_eq, ← card_labels L.top]
  let good (i : Fin 3) :=
    (L.point p).val ∈ (L.top i).val ∧ (L.point q).val ∈ (L.top i).val
  by_cases found : ∃ i, good i
  · obtain ⟨i, hi⟩ := found
    obtain ⟨b, bp⟩ := (L.pair_mem i p).mp hi.1
    have unique : (univ.filter (fun j : Fin 3 =>
        {(L.point p).val, (L.point q).val} ⊆ (L.top j).val)) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff,
        mem_singleton]
      constructor
      · intro hj
        obtain ⟨e, he⟩ := (L.pair_mem j p).mp hj.1
        exact (pairRow_injective (he.symm.trans bp)).1
      · rintro rfl
        exact hi
    rw [unique, card_singleton, ite_eq_left ⟨i,hi⟩]
  · have empty : (univ.filter (fun j : Fin 3 =>
        {(L.point p).val, (L.point q).val} ⊆ (L.top j).val)) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff,
        notMem_empty, iff_false]
      exact fun hj => found ⟨j,hj⟩
    rw [empty, card_empty, ite_eq_right found]

/-- A hypothetical tripled pentad has a marked-first Boolean hole matrix
with the degree and overlap constraints of the physical layout. -/
theorem hole_layout (F : Finset Points) (K : Points)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card) :
    ∃ L : PhysicalLayout F K,
      (∀ p, (L.row p).card = if p.val < 6 then 3 else 2) ∧
      (∀ c, (L.column c).card = 4) ∧
      (∀ c d, c ≠ d → (L.column c ∩ L.column d).card ≤ 2) ∧
      (∀ p q, p.val < 6 → q.val < 6 → p ≠ q → 1 ≤ (L.row p ∩ L.row q).card) ∧
      (∀ i, 2 ≤ (L.row (pairRow i 0) ∩ L.row (pairRow i 1)).card) := by
  obtain ⟨L⟩ := physical_layout_exists F K sz bal hk through
  exact ⟨L, fun p => L.row_size p sz bal hk through, fun c => L.column_size c sz hk,
    fun c d ne => L.column_overlap c d sz bal hk ne,
    fun p q hp hq ne => (L.row_overlap p q sz bal hk through hp hq ne).1,
    fun i => L.designated_overlap i sz bal hk through⟩

end Design16.PentadPilot
