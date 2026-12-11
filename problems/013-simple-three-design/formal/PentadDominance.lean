import PentadLayout

namespace Design16.PentadPilot
open Finset
open Design16.FourthOrder (Points)

private theorem zero_pair_accounting (L : PhysicalLayout F K) (p r : Fin 11)
    (seven : (layer F K 0).card = 7) :
    (throughLayer F K {(L.point p).val, (L.point r).val} 0).card +
      (L.row p).card + (L.row r).card = 7 + (L.row p ∩ L.row r).card := by
  classical
  let A := holeRow F K (L.point p).val
  let B := holeRow F K (L.point r).val
  have eq : throughLayer F K {(L.point p).val, (L.point r).val} 0 =
      layer F K 0 \ (A ∪ B) := by
    rw [throughLayer_eq]
    ext E
    by_cases hE : E ∈ layer F K 0 <;> simp [A, B, holeRow, hE, insert_subset_iff]
  have sub : A ∪ B ⊆ layer F K 0 :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have add := card_union_add_card_inter A B
  have le := card_le_card sub
  rw [L.row_eq_physical, L.row_eq_physical, L.row_pair_eq_physical, eq,
    card_sdiff_of_subset sub, seven]
  change 7 - (A ∪ B).card + A.card + B.card = 7 + (A ∩ B).card
  rw [seven] at le
  omega

private theorem hole_containment_zero (L : PhysicalLayout F K) (p q : Fin 11)
    (h : L.row q ⊆ L.row p) (B : Points) (hb : B ∈ layer F K 0)
    (hp : (L.point p).val ∈ B) : (L.point q).val ∈ B := by
  classical
  by_contra hq
  let c := L.zero.symm ⟨B,hb⟩
  have ident : (L.zero c).val = B := congrArg Subtype.val (L.zero.apply_symm_apply ⟨B,hb⟩)
  have rowQ : c ∈ L.row q := by simp [PhysicalLayout.row, PhysicalLayout.hole, ident, hq]
  have rowP := h rowQ
  simp [PhysicalLayout.row, PhysicalLayout.hole, ident, hp] at rowP

private theorem count_holes_on_row (L : PhysicalLayout F K) (p : Fin 11)
    (cols : ∀ c, (L.column c).card = 4) :
    (∑ r : Fin 11, (L.row p ∩ L.row r).card) = 4 * (L.row p).card := by
  classical
  have each (r : Fin 11) : (L.row p ∩ L.row r).card =
      ∑ c ∈ L.row p, (if L.hole r c = true then 1 else 0 : ℕ) := by
    rw [← sum_filter]
    have eq : (L.row p).filter (fun c => L.hole r c = true) = L.row p ∩ L.row r := by
      ext c
      simp [PhysicalLayout.row]
    rw [eq]
    simp
  simp_rw [each]
  rw [sum_comm]
  have cols' (c : Fin 7) : (∑ r : Fin 11, (if L.hole r c = true then 1 else 0 : ℕ)) = 4 := by
    rw [← sum_filter]
    simpa [PhysicalLayout.column] using cols c
  simp_rw [cols']
  simp [Nat.mul_comm]

private theorem distinct_points (L : PhysicalLayout F K) {p q : Fin 11} (ne : p ≠ q) :
    (L.point p).val ≠ (L.point q).val :=
  fun eq => ne (L.point.injective (Subtype.ext eq))

private theorem top_pair_unmarked (L : PhysicalLayout F K) (p q : Fin 11)
    (hq : 6 ≤ q.val) :
    (throughLayer F K {(L.point p).val, (L.point q).val} 5).card = 0 := by
  rw [L.top_pair_card]
  apply ite_eq_right
  rintro ⟨i, _, hi⟩
  obtain ⟨b, eq⟩ := (L.pair_mem i q).mp hi
  rw [eq, pairRow_val] at hq
  omega

private theorem through_three_containment (L : PhysicalLayout F K) (p q : Fin 11)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (hp : p.val < 6) (hq : 6 ≤ q.val) (under : L.row q ⊆ L.row p) :
    ∀ E ∈ throughLayer F K {(L.point p).val} 3, (L.point q).val ∈ E := by
  classical
  let x := (L.point p).val
  let y := (L.point q).val
  have nx : x ∉ K := (mem_sdiff.mp (L.point p).property).2
  have ny : y ∉ K := (mem_sdiff.mp (L.point q).property).2
  have ne : x ≠ y := distinct_points L (by intro eq; subst q; omega)
  have pair := (exterior_pair_counts F K {x,y} sz bal hk (by simp [nx,ny])
    (card_pair ne) through).1
  have hzero := (layer_profile F K sz bal hk through).1
  have zeros := zero_pair_accounting L p q hzero
  rw [inter_eq_right.mpr under, L.row_size p sz bal hk through, ite_eq_left hp] at zeros
  change (throughLayer F K {x,y} 0).card + 3 + _ = 7 + _ at zeros
  have zc : (throughLayer F K {x,y} 0).card = 4 := by omega
  change (throughLayer F K {x,y} 3).card + 3 + 3 * (throughLayer F K {x,y} 5).card =
    2 * (throughLayer F K {x,y} 0).card at pair
  have topZero : (throughLayer F K {x,y} 5).card = 0 := top_pair_unmarked L p q hq
  have throughBoth : (throughLayer F K {x,y} 3).card = 5 := by omega
  have single := (exterior_singleton_counts F K {x} sz bal hk (by simpa using nx)
    (by simp) through).2.2
  change (throughLayer F K {x} 3).card + 5 * (throughLayer F K {x} 5).card = 10 at single
  have topOne : (throughLayer F K {x} 5).card = 1 := by
    simpa [x,hp] using L.singleton_top_count p
  have throughOne : (throughLayer F K {x} 3).card = 5 := by omega
  have sub : throughLayer F K {x,y} 3 ⊆ throughLayer F K {x} 3 := by
    rw [throughLayer_eq, throughLayer_eq]
    intro E hE
    exact mem_filter.mpr ⟨(mem_filter.mp hE).1, singleton_subset_iff.mpr
      ((mem_filter.mp hE).2 (mem_insert_self _ _))⟩
  have eq : throughLayer F K {x,y} 3 = throughLayer F K {x} 3 :=
    eq_of_subset_of_card_le sub (by rw [throughBoth, throughOne])
  intro E hE
  rw [← eq, throughLayer_eq] at hE
  exact (mem_filter.mp hE).2 (mem_insert_of_mem (mem_singleton_self _))

private theorem pair_bound_of_containment (L : PhysicalLayout F K)
    (p q r : Fin 11)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (hp : p.val < 6) (hq : 6 ≤ q.val) (rp : r ≠ p) (rq : r ≠ q)
    (under : L.row q ⊆ L.row p) :
    (throughLayer F K {(L.point p).val,(L.point r).val} 0).card +
      (throughLayer F K {(L.point p).val,(L.point r).val} 3).card ≤ 5 := by
  classical
  let x := (L.point p).val
  let y := (L.point q).val
  let z := (L.point r).val
  let Z := throughLayer F K {x,z} 0
  let B := throughLayer F K {x,z} 3
  have h0 (E : Points) (he : E ∈ Z) : y ∈ E := by
    change E ∈ throughLayer F K {x,z} 0 at he
    rw [throughLayer_eq] at he
    exact hole_containment_zero L p q under E (mem_filter.mp he).1
      ((mem_filter.mp he).2 (mem_insert_self _ _))
  have h3 (E : Points) (he : E ∈ B) : y ∈ E := by
    apply through_three_containment L p q sz bal hk through hp hq under E
    change E ∈ throughLayer F K {x,z} 3 at he
    rw [throughLayer_eq] at he ⊢
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, singleton_subset_iff.mpr
      ((mem_filter.mp he).2 (mem_insert_self _ _))⟩
  have disj : Disjoint Z B := by
    apply Finset.disjoint_left.mpr
    intro E ez eb
    change E ∈ throughLayer F K {x,z} 0 at ez
    change E ∈ throughLayer F K {x,z} 3 at eb
    have t0 := (mem_filter.mp ez).2
    have t3 := (mem_filter.mp eb).2
    omega
  have targetSize : ({x,y,z} : Points).card = 3 := by
    have xy : x ≠ y := distinct_points L (by intro eq; subst q; omega)
    have xz : x ≠ z := distinct_points L (Ne.symm rp)
    have yz : y ≠ z := distinct_points L rq.symm
    rw [card_insert_of_notMem (by simp [xy,xz]), card_pair yz]
  have sub : Z ∪ B ⊆ F.filter ({x,y,z} ⊆ ·) := by
    intro E hE
    have place : E ∈ throughLayer F K {x,z} 0 ∨ E ∈ throughLayer F K {x,z} 3 :=
      mem_union.mp hE
    have yE : y ∈ E := place.elim (h0 E) (h3 E)
    have pair (j : ℕ) (mem : E ∈ throughLayer F K {x,z} j) : E ∈ F ∧ {x,z} ⊆ E := by
      rw [throughLayer_eq] at mem
      exact ⟨(mem_filter.mp (mem_filter.mp mem).1).1, (mem_filter.mp mem).2⟩
    obtain ⟨eF, pairE⟩ := place.elim (pair 0) (pair 3)
    refine mem_filter.mpr ⟨eF, ?_⟩
    simp only [insert_subset_iff, singleton_subset_iff] at pairE ⊢
    exact ⟨pairE.1,yE,pairE.2⟩
  have upper := card_le_card sub
  rw [card_union_of_disjoint disj, bal _ targetSize] at upper
  exact upper

theorem PhysicalLayout.no_unmarked_subrow (L : PhysicalLayout F K) (p q : Fin 11)
    (sz : ∀ E ∈ F, E.card = 7)
    (bal : ∀ U : Points, U.card = 3 → (F.filter (U ⊆ ·)).card = 5)
    (hk : K.card = 5) (through : 3 ≤ (F.filter (K ⊆ ·)).card)
    (hp : p.val < 6) (hq : 6 ≤ q.val) : ¬ L.row q ⊆ L.row p := by
  classical
  intro under
  let i : Fin 3 := ⟨p.val / 2, by omega⟩
  let b : Fin 2 := ⟨p.val % 2, by omega⟩
  let a : Fin 2 := ⟨1 - b.val, by omega⟩
  let m := pairRow i a
  have label : p = pairRow i b := by
    apply Fin.ext
    rw [pairRow_val]
    change p.val = 2 * (p.val / 2) + p.val % 2
    omega
  have hm : m.val < 6 := by
    dsimp only [m]
    rw [pairRow_val]
    omega
  have ab : a ≠ b := by
    intro eq
    have hv := congrArg Fin.val eq
    change 1 - b.val = b.val at hv
    omega
  have mp : m ≠ p := by
    intro eq
    rw [label] at eq
    have v := congrArg Fin.val eq
    dsimp only [m] at v
    simp only [pairRow_val] at v
    exact ab (Fin.ext (by omega))
  have pq : p ≠ q := by
    intro eq
    subst q
    omega
  have mq : m ≠ q := by
    intro eq
    rw [eq] at hm
    omega
  have paired (r : Fin 11) (rp : r ≠ p) :
      (∃ j : Fin 3, (L.point p).val ∈ (L.top j).val ∧ (L.point r).val ∈ (L.top j).val)
      ↔ r = m := by
    constructor
    · rintro ⟨j, jp, jr⟩
      obtain ⟨d, hd⟩ := (L.pair_mem j p).mp jp
      obtain ⟨e, he⟩ := (L.pair_mem j r).mp jr
      have vi := congrArg Fin.val (hd.symm.trans label)
      simp only [pairRow_val] at vi
      have ij : j = i := Fin.ext (by omega)
      subst j
      have eb : e ≠ b := by
        intro eq
        exact rp (he.trans (eq ▸ label.symm))
      have ea : e = a := by
        apply Fin.ext
        have neb : e.val ≠ b.val := fun h => eb (Fin.ext h)
        change e.val = 1 - b.val
        omega
      exact he.trans (congrArg (pairRow i) ea)
    · rintro rfl
      exact ⟨i, (L.pair_mem i p).mpr ⟨b,label⟩, (L.pair_mem i m).mpr ⟨a,rfl⟩⟩
  have rowP := L.row_size p sz bal hk through
  rw [ite_eq_left hp] at rowP
  have rowQ := L.row_size q sz bal hk through
  rw [ite_eq_right (by omega : ¬ q.val < 6)] at rowQ
  have ysum (r : Fin 11) : (L.row p ∩ L.row r).card =
      (if r.val < 6 then 1 else 0) + (if r = p then 2 else 0) +
      (if r = q then 2 else 0) + (if r = m then 1 else 0) := by
    by_cases rp : r = p
    · subst r
      simp [rowP, hp, pq, Ne.symm mp]
    by_cases rq : r = q
    · subst r
      simp [inter_eq_right.mpr under, rowQ, show ¬ q.val < 6 by omega, pq.symm, mq.symm]
    let x := (L.point p).val
    let z := (L.point r).val
    have xout := (mem_sdiff.mp (L.point p).property).2
    have zout := (mem_sdiff.mp (L.point r).property).2
    have xz : x ≠ z := distinct_points L (Ne.symm rp)
    have phys := (exterior_pair_counts F K {x,z} sz bal hk (by simp [x,z,xout,zout])
      (card_pair xz) through).1
    change (throughLayer F K {x,z} 3).card + 3 + 3 * (throughLayer F K {x,z} 5).card =
      2 * (throughLayer F K {x,z} 0).card at phys
    have top := L.top_pair_card p r
    change (throughLayer F K {x,z} 5).card = _ at top
    simp only [paired r rp] at top
    have upper := pair_bound_of_containment L p q r sz bal hk through hp hq rp rq under
    change (throughLayer F K {x,z} 0).card + (throughLayer F K {x,z} 3).card ≤ 5 at upper
    have acc := zero_pair_accounting L p r (layer_profile F K sz bal hk through).1
    change (throughLayer F K {x,z} 0).card + (L.row p).card + (L.row r).card =
      7 + (L.row p ∩ L.row r).card at acc
    rw [rowP, L.row_size r sz bal hk through] at acc
    by_cases rm : r = m
    · subst r
      have lower := (L.row_overlap p m sz bal hk through hp hm mp.symm).2
        ((paired m mp).mpr rfl)
      simp [hm, mp, mq] at acc top ⊢
      omega
    · have topZero : (throughLayer F K {x,z} 5).card = 0 :=
        top.trans (ite_eq_right rm)
      by_cases hr : r.val < 6
      · have lower := (L.row_overlap p r sz bal hk through hp hr (Ne.symm rp)).1
        simp [hr, rm, rp, rq] at acc ⊢
        omega
      · rw [ite_eq_right hr] at acc
        rw [ite_eq_right hr, ite_eq_right rp, ite_eq_right rq, ite_eq_right rm]
        omega
  have total := count_holes_on_row L p (fun c => L.column_size c sz hk)
  simp_rw [ysum] at total
  rw [rowP] at total
  have markTotal : (∑ r : Fin 11, (if r.val < 6 then 1 else 0 : ℕ)) = 6 := by decide
  simp [sum_add_distrib, markTotal] at total

end Design16.PentadPilot
