import OriginalFrameAudit
import ExchangeForestGraph

namespace CoverForty.Incidence
open Finset ExchangeForest

structure BalancedPartnerFamily (B : Blocks) where
  J : Type
  [finite : Fintype J]
  size : 2 ≤ Fintype.card J
  donor : J → Point
  target : J → Point
  donor_inj : Function.Injective donor
  target_inj : Function.Injective (fun j => row B (target j))
  disjoint : ∀ i j, donor i ≠ target j
  target_four : ∀ j, rank B (target j) = 4
  tails : J → Block
  heads : J → Block
  cores : J → Finset Block
  donor_row : ∀ j, row B (donor j) = insert (tails j) (cores j)
  target_row : ∀ j, row B (target j) = insert (heads j) (cores j)
  tail_fresh : ∀ j, tails j ∉ cores j
  head_fresh : ∀ j, heads j ∉ cores j
  flow : ∀ i : Block, (∑ j, (if tails j = i then 1 else 0 : Nat)) =
    ∑ j, (if heads j = i then 1 else 0 : Nat)

private theorem pairs_eq_or_swap {a b u v : Block}
    (ab : a ≠ b) (eq : ({a,b} : Finset Block) = {u,v}) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have am : a ∈ ({u,v} : Finset Block) := eq ▸ mem_insert_self a {b}
  have bm : b ∈ ({u,v} : Finset Block) := eq ▸ mem_insert_of_mem (mem_singleton_self b)
  simp only [mem_insert,mem_singleton] at am bm
  rcases am with ha | ha <;> rcases bm with hb | hb
  · exact (ab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (ab (ha.trans hb.symm)).elim

private theorem oriented {B : Blocks} {S : Finset Point} (lo : S ⊆ low B)
    {p : Point × Point} (hp : p ∈ representativeTriples B S) {u v : Block}
    (support : differingSupport B p = {u,v}) :
    ∃ x y : Point, ∃ C : Finset Block,
      ({x,y} : Finset Point) = {p.1,p.2} ∧ x ≠ y ∧
      row B x = insert u C ∧ row B y = insert v C ∧ u ∉ C ∧ v ∉ C := by
  obtain ⟨mem,less,hit⟩ := mem_filter.mp hp
  obtain ⟨ps,qs⟩ := mem_product.mp mem
  obtain ⟨a,b,ab,af,bf,ax,by',e⟩ :=
    triple_rows_split (mem_filter.mp (lo ps)).2 (mem_filter.mp (lo qs)).2 hit
  rcases pairs_eq_or_swap ab (e.symm.trans support) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p.1,p.2,_,rfl,ne_of_lt less,ax,by',af,bf⟩
  · exact ⟨p.2,p.1,_,pair_comm _ _,ne_of_gt less,by',ax,bf,af⟩

private theorem family_of_edges {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B)
    (rows : Set.InjOn (row B) (S : Set Point)) {J : Type} [Fintype J]
    (size : 2 ≤ Fintype.card J) (pair : J → Point × Point) (pair_inj : Function.Injective pair)
    (live : ∀ j, pair j ∈ representativeTriples B S)
    (tails heads : J → Block)
    (support : ∀ j, differingSupport B (pair j) = {tails j,heads j})
    (flow : ∀ i : Block, (∑ j, (if tails j = i then 1 else 0 : Nat)) =
      ∑ j, (if heads j = i then 1 else 0 : Nat)) :
    Nonempty (BalancedPartnerFamily B) := by
  have align j := oriented lo (live j) (support j)
  choose x y C points separate source target tailFresh headFresh using align
  have xpair (j : J) : x j ∈ ({(pair j).1,(pair j).2} : Finset Point) :=
    points j ▸ mem_insert_self _ _
  have ypair (j : J) : y j ∈ ({(pair j).1,(pair j).2} : Finset Point) :=
    points j ▸ mem_insert_of_mem (mem_singleton_self _)
  have inside (j : J) : ({(pair j).1,(pair j).2} : Finset Point) ⊆ S := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (live j)).1
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    exact hp.elim (· ▸ a) (· ▸ b)
  have same_index (i j : J) {p q : Point}
      (hp : p ∈ ({(pair i).1,(pair i).2} : Finset Point))
      (hq : q ∈ ({(pair j).1,(pair j).2} : Finset Point))
      (same : p = q) : i = j := by
    by_contra ne
    exact (disjoint_left.mp
      (representativeTriples_disjoint full cov lo rows (live i) (live j)
        (fun e => ne (pair_inj e)))) hp (same.symm ▸ hq)
  have dis (i j : J) (h : x i = y j) : False := by
    have e := same_index i j (xpair i) (ypair j) h
    subst j
    exact separate i h
  exact ⟨{
    J := J
    size := size
    donor := x
    target := y
    donor_inj := fun i j h => same_index i j (xpair i) (xpair j) h
    target_inj := fun i j h => same_index i j (ypair i) (ypair j)
      (rows (inside i (ypair i)) (inside j (ypair j)) h)
    disjoint := dis
    target_four := fun j => (mem_filter.mp (lo (inside j (ypair j)))).2
    tails := tails
    heads := heads
    cores := C
    donor_row := source
    target_row := target
    tail_fresh := tailFresh
    head_fresh := headFresh
    flow := flow
  }⟩

theorem family_of_parallel_supports {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B)
    (rows : Set.InjOn (row B) (S : Set Point)) {p q : Point × Point}
    (hp : p ∈ representativeTriples B S) (hq : q ∈ representativeTriples B S)
    (ne : p ≠ q) (same : differingSupport B p = differingSupport B q) :
    Nonempty (BalancedPartnerFamily B) := by
  obtain ⟨pm,_,hit⟩ := mem_filter.mp hp
  obtain ⟨a,b,_,_,_,_,_,support⟩ :=
    triple_rows_split (mem_filter.mp (lo (mem_product.mp pm).1)).2
      (mem_filter.mp (lo (mem_product.mp pm).2)).2 hit
  let pair : Fin 2 → Point × Point := ![p,q]
  let tails : Fin 2 → Block := ![a,b]
  let heads : Fin 2 → Block := ![b,a]
  apply family_of_edges full cov lo rows (by decide) pair ?injective ?live tails heads ?support ?flow
  case injective =>
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  · intro j
    fin_cases j
    · exact hp
    · exact hq
  · intro j
    fin_cases j
    · exact support
    · exact same.symm.trans (support.trans (pair_comm _ _))
  · intro i
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    exact Nat.add_comm _ _

private theorem sum_list_indices {α : Type} (l : List α) (weight : α → Nat) :
    (∑ j : Fin l.length, weight (l.get j)) = (l.map weight).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [Fin.sum_univ_succ]

theorem family_of_support_cycle {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B)
    (rows : Set.InjOn (row B) (S : Set Point)) {v : Block}
    (cycle : (graph ((representativeTriples B S).image (differingSupport B))).Walk v v)
    (closed : cycle.IsCycle) : Nonempty (BalancedPartnerFamily B) := by
  let E := (representativeTriples B S).image (differingSupport B)
  let J := Fin cycle.darts.length
  let d (i : J) : (graph E).Dart := cycle.darts.get i
  have live (j : J) : ∃ p ∈ representativeTriples B S, differingSupport B p = {(d j).fst,(d j).snd} :=
    mem_image.mp ((graph_adj E _ _).mp (d j).adj).2
  choose pair mem support using live
  have noRepeat : (cycle.darts.map SimpleGraph.Dart.edge).Nodup :=
    cycle.edges_eq_map_darts ▸ closed.isTrail.edges_nodup
  have pairInj : Function.Injective pair := by
    intro i j same
    have h : ({(d i).fst,(d i).snd} : Finset Block) = {(d j).fst,(d j).snd} :=
      (support i).symm.trans (same ▸ support j)
    have eD : (d i).edge = (d j).edge := by
      rcases pairs_eq_or_swap (d i).adj.1 h with ⟨left,right⟩ | ⟨left,right⟩
      · unfold SimpleGraph.Dart.edge
        rw [left,right]
      · unfold SimpleGraph.Dart.edge
        rw [left,right,Sym2.eq_swap]
    apply Fin.ext
    apply noRepeat.getElem_inj_iff.mp
    rw [List.getElem_map, List.getElem_map]
    exact eD
    · simpa only [List.length_map] using j.isLt
    · simpa only [List.length_map] using i.isLt
  have size : 2 ≤ Fintype.card J := by
    have three := closed.three_le_length
    simp only [J,Fintype.card_fin,cycle.length_darts]
    omega
  apply family_of_edges full cov lo rows size pair pairInj mem (fun j => (d j).fst)
    (fun j => (d j).snd) support
  intro i
  change (∑ j : Fin cycle.darts.length, (fun x : (graph E).Dart => if x.fst = i then 1 else 0) (cycle.darts.get j)) =
    ∑ j : Fin cycle.darts.length, (fun x : (graph E).Dart => if x.snd = i then 1 else 0) (cycle.darts.get j)
  rw [sum_list_indices cycle.darts (fun x => if x.fst = i then 1 else 0),
    sum_list_indices cycle.darts (fun x => if x.snd = i then 1 else 0)]
  exact closed_walk_darts_balance cycle (fun j => if j = i then 1 else 0)

/-- A cycle or parallel support produces a balanced family of exchanges. -/
theorem differingSupport_injective_acyclic_of_no_family {B : Blocks}
    (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B) {S : Finset Point}
    (lo : S ⊆ low B) (rows : Set.InjOn (row B) (S : Set Point))
    (no : ¬ Nonempty (BalancedPartnerFamily B)) :
    Set.InjOn (differingSupport B) (representativeTriples B S : Set (Point × Point)) ∧
      (graph ((representativeTriples B S).image (differingSupport B))).IsAcyclic := by
  constructor
  · intro p hp q hq hs
    by_contra ne
    exact no (family_of_parallel_supports full cov lo rows hp hq ne hs)
  · intro v path cycle
    exact no (family_of_support_cycle full cov lo rows path cycle)

#print axioms family_of_parallel_supports
#print axioms family_of_support_cycle
#print axioms differingSupport_injective_acyclic_of_no_family
end CoverForty.Incidence
