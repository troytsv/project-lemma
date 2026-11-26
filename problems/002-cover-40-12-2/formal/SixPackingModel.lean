import SixBoundary
import SmallCoreSelect
import RelabelCover
import FivePackingSplit
import CoreExtend6

/-! A state retains all physical low singletons, including at the rank-five boundary. -/
namespace CoverForty.SixPacking

open Finset Incidence SmallCore BranchPrice PackingSearch GradedPrice
open FivePacking (support support_cons support_mono support_card_le reindex reindex_eq mask_injective)

variable {d : ℕ} (codes : Fin d → ℕ)

def core : Fin d → Mask := fun j => maskRow (codes j)

def baseCodes : List ℕ := List.ofFn codes ++ List.ofFn codes

def base : Prefix := rowsOfMasks (baseCodes codes)

def Realized (F : Finset Mask) : Prop :=
  ∃ B : Blocks, (∀ i, (B i).card = 12) ∧ L14.CoversPairs B ∧
    ∃ P K : Finset Point, P ∪ K = low B ∧ Disjoint P K ∧ P.card = 2*d ∧
      prefixRows B P = base codes ∧ K.image (row B) = F ∧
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

theorem realized_good {F : Finset Mask} (h : Realized codes F) : PrefixGood (base codes + F.val) := by
  obtain ⟨B,full,cov,P,K,parts,sep,_,baseEq,f,one⟩ := h
  have h := physical_prefixGood full cov (show P ∪ K ⊆ low B from le_of_eq parts)
  rwa [sample_prefix_eq sep f one,baseEq] at h

theorem realized_boundary {F : Finset Mask} (h : Realized codes F) (small : d ≤ 10) (target : F.card = 20 - 2*d) :
    BoundaryGood (base codes + F.val) := by
  obtain ⟨B,full,cov,P,K,parts,sep,pc,baseEq,f,one⟩ := h
  have kc : K.card = 20 - 2*d := by
    have inj : Set.InjOn (row B) (K : Set Point) := fun x hx y _ eq => (one x hx y eq.symm).symm
    rw [← card_image_of_injOn inj,f,target]
  have lo : (low B).card = 20 := by rw [← parts, card_union_of_disjoint sep,pc,kc]; omega
  have h := physical_boundary_good full cov lo
  rwa [← parts,sample_prefix_eq sep f one,baseEq] at h

theorem stable {F : Finset Mask} (h : Realized codes F) (e : Equiv.Perm Block)
    (fix : (base codes).map (move e) = base codes) : Realized codes (moveFamily e F) := by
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

theorem physical_singleton_pool (small : d ≤ 10)
    (shape : ∀ j, (core codes j).card = 4)
    (base_slots : base codes = (univ : Finset (Fin d × Bool)).val.map (fun t => core codes t.1))
    {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T) :
    let F := ((low B) \ fixedPoints slots).image (row B)
    Realized codes F ∧ 20 - 2*d ≤ F.card ∧ ∀ T ∈ F,
      T.card = 4 ∧ T ∉ base codes ∧ (∀ j, (core codes j ∩ T).Nonempty) ∧
        (∑ j, rowExcess (core codes j) T) ≤ 2 := by
  have cap (i : Block) := (full i).le
  let P := fixedPoints slots
  have pLow : P ⊆ low B := fixedPoints_low shape realizes
  have pc : P.card = 2*d := fixedPoints_card slots
  have enough := (population cap cov).1
  have pk := card_sdiff_of_subset pLow
  obtain ⟨sel⟩ := select_singletons_of_population (target := (low B).card - 2*d)
    cap cov slots (core codes) realizes all (by omega)
  let K := sel.K
  have separate : Disjoint P K := sel.separate
  have same : K = low B \ P := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_sdiff.mpr ⟨sel.only_low hx,fun px => disjoint_left.mp separate px hx⟩
    · rw [pk,pc,sel.card]
  have parts : P ∪ K = low B := by rw [same,union_comm,sdiff_union_of_subset pLow]
  have baseEq : prefixRows B P = base codes := by
    rw [prefixRows,show P = fixedPoints slots from rfl,fixedPoints,map_val,Multiset.map_map,base_slots]
    exact Multiset.map_congr rfl (fun p _ => realizes p.1 p.2)
  let F := K.image (row B)
  obtain ⟨admit,fc⟩ := physical_admissible cap cov pLow sel.only_low separate sel.singleton
  change Admissible (prefixRows B P) F at admit
  rw [baseEq] at admit
  change F.card = K.card at fc
  have atLeast : 20 - 2*d ≤ F.card := by rw [fc,sel.card]; omega
  change Realized codes (((low B) \ P).image (row B)) ∧ _
  rw [← same]
  refine ⟨⟨B,full,cov,P,K,parts,separate,pc,baseEq,rfl,sel.singleton⟩,atLeast,?_⟩
  intro T ht
  have c4 := admit.rank_four T ht
  have own : rowExcess T T = 3 := by simp [rowExcess,c4]
  have diag := single_le_sum (f := rowExcess T) (fun _ _ => Nat.zero_le _) ht
  rw [own] at diag
  have charge := (Nat.add_le_add_left diag (prefixCharge (base codes) T)).trans (admit.self_budget T ht)
  have exactCharge : prefixCharge (base codes) T = 2 * ∑ j, rowExcess (core codes j) T := by
    rw [prefixCharge,base_slots,Multiset.map_map]
    change (∑ p : Fin d × Bool, rowExcess T (core codes p.1)) = _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,two_mul]
    simp [rowExcess,inter_comm]
  refine ⟨c4,admit.fresh T ht,fun j => admit.hits_prefix _ ?_ T ht,?_⟩
  · rw [base_slots]
    exact Multiset.mem_map.mpr ⟨(j,false),by simp,rfl⟩
  · rw [exactCharge] at charge
    omega

theorem structural_pool (small : d ≤ 10)
    (shape : ∀ j, (core codes j).card = 4)
    (base_slots : base codes = (univ : Finset (Fin d × Bool)).val.map (fun t => core codes t.1))
    {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T) :
    ∃ F, Realized codes F ∧ 20 - 2*d ≤ F.card ∧ ∀ T ∈ F,
      T.card = 4 ∧ T ∉ base codes ∧ (∀ j, (core codes j ∩ T).Nonempty) ∧
        (∑ j, rowExcess (core codes j) T) ≤ 2 :=
  ⟨_,physical_singleton_pool codes small shape base_slots full cov slots realizes all⟩

#print axioms physical_singleton_pool

end CoverForty.SixPacking
