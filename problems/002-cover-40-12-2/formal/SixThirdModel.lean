import SixBoundary
import SmallCoreSelect
import RelabelCover
import FivePackingSplit
import CoreExtend6

/-! A state retains all physical low singletons, including at the rank-five boundary. -/
namespace CoverForty.SixThird

open Finset Incidence SmallCore BranchPrice PackingSearch GradedPrice
open FivePacking (support support_cons support_mono support_card_le reindex reindex_eq mask_injective)

def codes : Fin 6 → ℕ := CoreExtend.sixRepresentatives[2]!

def core : Fin 6 → Mask := fun j => maskRow (codes j)

def baseCodes : List ℕ := List.ofFn codes ++ List.ofFn codes

def base : Prefix := rowsOfMasks baseCodes

set_option maxRecDepth 10000 in
theorem base_slots : base = (univ : Finset (Fin 6 × Bool)).val.map (fun t => core t.1) :=
  by decide +kernel

def Realized (F : Finset Mask) : Prop :=
  ∃ B : Blocks, (∀ i, (B i).card = 12) ∧ L14.CoversPairs B ∧
    ∃ P K : Finset Point, P ∪ K = low B ∧ Disjoint P K ∧ P.card = 12 ∧
      prefixRows B P = base ∧ K.image (row B) = F ∧
        (∀ x ∈ K, ∀ y, row B y = row B x → y = x)

theorem sample_prefix_eq {B : Blocks} {P K : Finset Point} (sep : Disjoint P K)
    {F : Finset Mask} (f : K.image (row B) = F)
    (one : ∀ x ∈ K, ∀ y, row B y = row B x → y = x) :
    prefixRows B (P ∪ K) = prefixRows B P + F.val := by
  have mapK : F.val = K.val.map (row B) := by
    rw [← f]
    apply image_val_of_injOn
    intro x hx y _ eq
    exact (one x hx y eq.symm).symm
  simp only [prefixRows,union_val,← Multiset.add_eq_union_iff_disjoint.mpr (disjoint_val.mpr sep),
    Multiset.map_add,mapK]

theorem realized_good {F : Finset Mask} (h : Realized F) : PrefixGood (base + F.val) := by
  obtain ⟨B,full,cov,P,K,parts,sep,_,baseEq,f,one⟩ := h
  have h := physical_prefixGood full cov (show P ∪ K ⊆ low B from le_of_eq parts)
  rwa [sample_prefix_eq sep f one,baseEq] at h

theorem realized_boundary {F : Finset Mask} (h : Realized F) (eight : F.card = 8) :
    BoundaryGood (base + F.val) := by
  obtain ⟨B,full,cov,P,K,parts,sep,pc,baseEq,f,one⟩ := h
  have kc : K.card = 8 := by
    have inj : Set.InjOn (row B) (K : Set Point) := fun x hx y _ eq => (one x hx y eq.symm).symm
    rw [← card_image_of_injOn inj,f,eight]
  have lo : (low B).card = 20 := by rw [← parts, card_union_of_disjoint sep,pc,kc]
  have h := physical_boundary_good full cov lo
  rwa [← parts,sample_prefix_eq sep f one,baseEq] at h

theorem stable {F : Finset Mask} (h : Realized F) (e : Equiv.Perm Block)
    (fix : base.map (move e) = base) : Realized (moveFamily e F) := by
  obtain ⟨B,full,cov,P,K,parts,sep,pc,baseEq,f,one⟩ := h
  refine ⟨relabel B e,fun i => full (e.symm i),relabel_cov cov e,P,K,?_,sep,pc,?_,?_,?_⟩
  · simpa only [relabel_low] using parts
  · have p : prefixRows (relabel B e) P = (prefixRows B P).map (move e) := by
      simp only [prefixRows,Multiset.map_map,Function.comp_def,relabel_row,move]
    rwa [baseEq,fix] at p
  · rw [relabel_futureRows,f]
  · intro x hx y eq
    rw [relabel_row,relabel_row] at eq
    exact one x hx y (map_injective _ eq)

theorem structural_pool {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) :
    ∃ F, Realized F ∧ 8 ≤ F.card ∧ ∀ T ∈ F,
      T.card = 4 ∧ T ∉ base ∧ (∀ j, (core j ∩ T).Nonempty) ∧
        (∑ j, rowExcess (core j) T) ≤ 2 := by
  have cap (i : Block) := (full i).le
  have shape : ∀ j, (core j).card = 4 := by decide +kernel
  let P := fixedPoints slots
  have pLow : P ⊆ low B := fixedPoints_low shape realizes
  have pc : P.card = 12 := fixedPoints_card slots
  have enough := (population cap cov).1
  have pk := card_sdiff_of_subset pLow
  obtain ⟨sel⟩ := select_singletons_of_population (target := (low B).card - 12)
    cap cov slots core realizes all (by omega)
  let K := sel.K
  have separate : Disjoint P K := sel.separate
  have same : K = low B \ P := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_sdiff.mpr ⟨sel.only_low hx,fun px => disjoint_left.mp separate px hx⟩
    · rw [pk,pc,sel.card]
  have parts : P ∪ K = low B := by rw [same,union_comm,sdiff_union_of_subset pLow]
  have baseEq : prefixRows B P = base := by
    rw [prefixRows,show P = fixedPoints slots from rfl,fixedPoints,map_val,Multiset.map_map,base_slots]
    exact Multiset.map_congr rfl (fun p _ => realizes p.1 p.2)
  let F := K.image (row B)
  obtain ⟨admit,fc⟩ := physical_admissible cap cov pLow sel.only_low separate sel.singleton
  change Admissible (prefixRows B P) F at admit
  rw [baseEq] at admit
  change F.card = K.card at fc
  have atLeast : 8 ≤ F.card := by rw [fc,sel.card]; omega
  refine ⟨F,⟨B,full,cov,P,K,parts,separate,pc,baseEq,rfl,sel.singleton⟩,atLeast,?_⟩
  intro T ht
  have c4 := admit.rank_four T ht
  have own : rowExcess T T = 3 := by simp [rowExcess,c4]
  have diag := single_le_sum (f := rowExcess T) (fun _ _ => Nat.zero_le _) ht
  rw [own] at diag
  have charge := (Nat.add_le_add_left diag (prefixCharge base T)).trans (admit.self_budget T ht)
  have exactCharge : prefixCharge base T = 2 * ∑ j, rowExcess (core j) T := by
    rw [prefixCharge,base_slots,Multiset.map_map]
    change (∑ p : Fin 6 × Bool, rowExcess T (core p.1)) = _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,two_mul]
    simp [rowExcess,inter_comm]
  refine ⟨c4,admit.fresh T ht,fun j => admit.hits_prefix _ ?_ T ht,?_⟩
  · rw [base_slots]
    exact Multiset.mem_map.mpr ⟨(j,false),by simp,rfl⟩
  · rw [exactCharge] at charge
    omega

#print axioms structural_pool

end CoverForty.SixThird
