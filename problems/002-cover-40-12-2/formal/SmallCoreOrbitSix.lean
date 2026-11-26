import SmallCoreOrbitSearch
import SmallCoreSelect
import CoreExtend6

/-! An exact source domain for the first six-double representative. -/
namespace CoverForty.SmallCore

open Finset Incidence

def sixCoreOne : Fin 6 → Mask := CoreExtend.decode (CoreExtend.sixRepresentatives[0]!)

def sixPrefix : Prefix :=
  (univ : Finset (Fin 6 × Bool)).val.map (fun slot => sixCoreOne slot.1)

def allRankMasks (n : ℕ) : List Mask :=
  ((List.ofFn (id : Block → Block)).sublistsLen n).map List.toFinset

theorem allRankMasks_toFinset (n : ℕ) :
    (allRankMasks n).toFinset = (univ : Finset Block).powersetCard n := by
  let coordinates := List.ofFn (id : Block → Block)
  have noDup : coordinates.Nodup := List.nodup_ofFn_ofInjective (fun _ _ h => h)
  ext T
  rw [mem_powersetCard,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨sub,hc⟩ := List.mem_sublistsLen.mp hm
    exact ⟨subset_univ _,(List.toFinset_card_of_nodup (sub.nodup noDup)).trans hc⟩
  · rintro ⟨_,size⟩
    let m := coordinates.filter fun i => decide (i ∈ T)
    have sub : List.Sublist m coordinates := List.filter_sublist
    have eq : m.toFinset = T := by
      ext i
      simp only [m,coordinates,List.mem_toFinset,List.mem_filter,List.mem_ofFn,id_eq,decide_eq_true_eq]
      exact ⟨fun h => h.2,fun h => ⟨⟨i,rfl⟩,h⟩⟩
    have length : m.length = n := by
      rw [← List.toFinset_card_of_nodup (sub.nodup noDup),eq,size]
    exact List.mem_map.mpr ⟨m,List.mem_sublistsLen.mpr ⟨sub,length⟩,eq⟩

def sixAllowed (T : Mask) : Prop :=
  T ∉ sixPrefix.toFinset ∧ prefixCharge sixPrefix T ≤ 5 ∧
    ∀ R ∈ sixPrefix.toFinset, (R ∩ T).Nonempty ∧ rowExcess R T ≤ 2

private instance (T : Mask) : Decidable (sixAllowed T) := by
  unfold sixAllowed
  infer_instance

def sixPool : List Mask :=
  (allRankMasks 4).filter fun T => decide (sixAllowed T)

theorem six_pool_complete :
    ((univ : Finset Block).powersetCard 4).filter sixAllowed = sixPool.toFinset := by
  rw [sixPool,← allRankMasks_toFinset 4,List.filter_toFinset]

private theorem six_four : ∀ j, (sixCoreOne j).card = 4 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem six_excess : ∀ i j : Fin 6,
    rowExcess (sixCoreOne i) (sixCoreOne j) = if i = j then 3 else 0 := by
  decide +kernel

private theorem six_rooms : ∀ T ∈ sixPrefix.toFinset, protectedRoom sixPrefix T = 2 := by
  intro T ht
  obtain ⟨slot,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ht)
  have charge :
      prefixCharge sixPrefix (sixCoreOne slot.1) =
        ∑ a : Fin 6 × Bool, rowExcess (sixCoreOne slot.1) (sixCoreOne a.1) := by
    rw [prefixCharge,sixPrefix,Multiset.map_map]
    rfl
  rw [protectedRoom,charge,Fintype.sum_prod_type]
  simp [six_excess,eq_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- If the exact nine-singleton search fails, this normalized six-double
representative permits at most twenty low points. -/
theorem six_core_one_low_le_twenty (six_no_search : search sixPrefix 9 sixPool = false) {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = sixCoreOne j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, sixCoreOne j = T) :
    (low B).card ≤ 20 := by
  by_contra! more
  have cap (i : Block) := (full i).le
  let P := fixedPoints slots
  have pLow : P ⊆ low B := fixedPoints_low six_four realizes
  obtain ⟨sel⟩ := select_singletons_of_population cap cov slots sixCoreOne realizes all
    (target := 9) (by omega)
  let F := sel.K.image (row B)
  have eqP : prefixRows B P = sixPrefix := by
    rw [prefixRows,show P = fixedPoints slots from rfl,fixedPoints,map_val,Multiset.map_map,sixPrefix]
    apply Multiset.map_congr rfl
    intro slot _
    exact realizes slot.1 slot.2
  obtain ⟨admissible,count⟩ := physical_admissible cap cov
    pLow sel.only_low sel.separate sel.singleton
  have prop : Admissible sixPrefix F := eqP ▸ admissible
  have sub : F ⊆ sixPool.toFinset := by
    intro T ht
    rw [← six_pool_complete]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,prop.rank_four T ht⟩,?_⟩
    refine ⟨fun h => prop.fresh T ht (Multiset.mem_toFinset.mp h),?_,?_⟩
    · have budget := prop.self_budget T ht
      have total := single_le_sum (f := rowExcess T) (fun _ _ => Nat.zero_le _) ht
      have own : rowExcess T T = 3 := by simp [rowExcess,prop.rank_four T ht]
      rw [own] at total
      have localBound := (Nat.add_le_add_left total (prefixCharge sixPrefix T)).trans budget
      omega
    · intro R hr
      have hr' := Multiset.mem_toFinset.mp hr
      have total := single_le_sum (f := rowExcess R) (fun _ _ => Nat.zero_le _) ht
      have budget := prop.protected_budget R hr'
      rw [six_rooms R hr] at budget
      exact ⟨prop.hits_prefix R hr' T ht,total.trans budget⟩
  have good := physical_prefixGood full cov
    (show P ∪ sel.K ⊆ low B from union_subset pLow sel.only_low)
  have mapK : F.val = sel.K.val.map (row B) := by
    apply image_val_of_injOn
    intro x hx y _ eq
    exact (sel.singleton x hx y eq.symm).symm
  have rowsUnion : prefixRows B (P ∪ sel.K) = prefixRows B P + F.val := by
    unfold prefixRows
    rw [union_val,← Multiset.add_eq_union_iff_disjoint.mpr (disjoint_val.mpr sel.separate),
      Multiset.map_add,mapK]
  rw [rowsUnion,eqP] at good
  have found := search_complete sixPrefix sixPool sub good
  change F.card = _ at count
  rw [count,sel.card,six_no_search] at found
  cases found

#print axioms six_core_one_low_le_twenty

end CoverForty.SmallCore
