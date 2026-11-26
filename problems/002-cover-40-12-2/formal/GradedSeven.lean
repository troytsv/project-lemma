import GradedPrice
import ElevenCore

/-! The ungraded price at the fifth normalized seven-line representative. -/
namespace CoverForty.GradedSeven
open Finset Incidence BranchPrice PriceCertificate GradedPrice

def coreTwo : Fin 7 → ℕ := ![15,113,897,1218,2338,4626,7169]

private def protectedTwo (j : Fin 7) : Finset Block := maskRow (coreTwo j)
private def weightTwo : Block → ℕ := ![0,0,3,3,0,0,0,0,0,0,0,0,0,0,0]
private def costTwo : Finset Block → ℕ := priceCost protectedTwo weightTwo (fun _ => 1)
private def exceptional : Finset Block := maskRow 24579

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem poolTwo :
    ∀ m ∈ initialPool coreTwo, 3 ≤ costTwo (maskRow m) ∨ m = 3 := by decide +kernel

private theorem addCostTwo : ∀ i ∉ exceptional, 3 ≤ costTwo (insert i (maskRow 3)) := by
  decide

private theorem gradeTwo {R : Finset Block} (rankFour : 4 ≤ R.card)
    (hits : ∀ j, (R ∩ protectedTwo j).Nonempty) :
    3 ≤ costTwo R ∨ R = exceptional ∧ 1 ≤ costTwo R := by
  obtain ⟨m,hm,sub⟩ := initial_dominates coreTwo hits
  have costMono := priceCost_mono protectedTwo weightTwo (fun _ => 1) sub
  rcases poolTwo m hm with good | rfl
  · exact Or.inl (good.trans costMono)
  by_cases good : 3 ≤ costTwo R
  · exact Or.inl good
  have small : R ⊆ exceptional := by
    intro i hi
    by_contra absent
    apply good
    exact (addCostTwo i absent).trans (priceCost_mono protectedTwo weightTwo _
      (insert_subset hi sub))
  have excFour : exceptional.card = 4 := by decide
  exact Or.inr ⟨eq_of_subset_of_card_le small (excFour ▸ rankFour),
    (show 1 ≤ costTwo (maskRow 3) by decide).trans costMono⟩

set_option maxHeartbeats 1000000 in
/-- The only underpriced residual row is a single four-type. At exactly seven
doubled types its deficit is charged at most once. -/
theorem exclude_core_two {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (slots : Fin 7 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (coreTwo j))
    (exactSeven : (ElevenCore.doubledTypes B).card = 7) : False := by
  classical
  let anchor (j : Fin 7) := slots (j,false)
  have four (j : Fin 7) : (protectedTwo j).card = 4 := (by decide : ∀ j, (protectedTwo j).card = 4) j
  have anchorLow (j : Fin 7) : rank B (anchor j) = 4 := by
    change (row B (slots (j,false))).card = 4
    rw [realizes]
    exact four j
  have price := all_point_price_bound cap cov anchor anchorLow weightTwo (fun _ => 1)
  change (∑ x : Point, priceCost (fun j => row B (slots (j,false))) weightTwo
    (fun _ => 1) (row B x)) ≤ 128 at price
  simp only [realizes] at price
  change (∑ x : Point, costTwo (row B x)) ≤ 128 at price
  let fixed : Finset Point := univ.map slots
  let residual : Finset Point := univ \ fixed
  have res26 : residual.card = 26 := by
    simp [residual,fixed,card_sdiff_of_subset (subset_univ _)]
  have spent : (∑ x ∈ fixed, costTwo (row B x)) = 54 := by
    simp only [fixed,sum_map,Fintype.sum_prod_type,realizes]
    exact (by decide : (∑ j : Fin 7, ∑ _c : Bool, costTwo (protectedTwo j)) = 54)
  have residualPrice : (∑ x ∈ residual, costTwo (row B x)) ≤ 74 := by
    have dis : Disjoint residual fixed := disjoint_left.mpr (by simp [residual])
    have split := sum_union (f := fun x => costTwo (row B x)) dis
    rw [show residual ∪ fixed = univ from sdiff_union_of_subset (subset_univ _),spent] at split
    omega
  let doubled := (univ : Finset (Fin 7)).image protectedTwo
  have doubled7 : doubled.card = 7 := by
    have inj : Function.Injective protectedTwo := by
      intro x y e
      exact (by decide : ∀ x y : Fin 7, protectedTwo x = protectedTwo y → x = y) x y e
    simp [doubled,card_image_of_injective _ inj]
  have dsub : doubled ⊆ ElevenCore.doubledTypes B := by
    intro T hT
    obtain ⟨j,_,rfl⟩ := mem_image.mp hT
    apply ElevenCore.mem_doubledTypes.mpr
    refine ⟨four j,slots (j,false),slots (j,true),?_,realizes j false,realizes j true⟩
    intro eq
    have clash := congrArg Prod.snd (slots.injective eq)
    simp at clash
  have allDoubles : ElevenCore.doubledTypes B = doubled :=
    (eq_of_subset_of_card_le dsub (by omega)).symm
  have noExceptional : exceptional ∉ ElevenCore.doubledTypes B := by
    rw [allDoubles]
    exact (by decide : exceptional ∉ (univ : Finset (Fin 7)).image protectedTwo)
  let cheap := residual.filter (fun x => row B x = exceptional)
  have atMostOne : cheap.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra! ne
    apply noExceptional
    exact ElevenCore.mem_doubledTypes.mpr ⟨by decide,x,y,ne,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have pay (x : Point) (hx : x ∈ residual) :
      3 ≤ costTwo (row B x) + if x ∈ cheap then 2 else 0 := by
    have meets (j : Fin 7) : (row B x ∩ protectedTwo j).Nonempty := by
      rw [show protectedTwo j = row B (slots (j,false)) from (realizes j false).symm]
      exact card_pos.mp (positive_hits cov x (slots (j,false)))
    rcases gradeTwo (min_rank cap cov x) meets with good | ⟨eq,one⟩
    · omega
    · simp only [show x ∈ cheap from mem_filter.mpr ⟨hx,eq⟩,ite_true]
      omega
  have total := sum_le_sum pay
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,res26,sum_add_distrib] at total
  have extra : (∑ x ∈ residual, if x ∈ cheap then 2 else 0) = cheap.card * 2 := by
    rw [← sum_filter]
    have filt : residual.filter (fun x => x ∈ cheap) = cheap := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hx⟩⟩
    rw [filt]
    simp
  rw [extra] at total
  omega

def coreFive : Fin 7 → ℕ := ![135,281,609,1066,2130,4172,8244]

private def priceFive : Price 7 where
  unit := 4
  coords := ![0,0,0,0,0,0,0,1,1,1,1,1,1,1,0]
  extras := fun _ => 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem validFive :
    (Tree.leaf priceFive).Valid (fun j => maskRow (coreFive j)) (initialPool coreFive) := by
  decide +kernel

/-- The fifth seven-line representative is ruled out by a single integer price. -/
theorem exclude_core_five {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (slots : Fin 7 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (coreFive j)) : False :=
  exclude_branched_doubled_core cap cov coreFive (by decide) slots realizes
    (.leaf priceFive) validFive

#print axioms exclude_core_five
#print axioms exclude_core_two
end CoverForty.GradedSeven
