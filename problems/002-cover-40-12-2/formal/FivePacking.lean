import PackingResources
import SmallCoreSelect
import BranchPrice

namespace CoverForty.FivePacking
open Finset Incidence SmallCore PackingSearch
abbrev decode := BranchPrice.maskRow

def core : Fin 5 → Mask := fun j => decode (![15,113,897,1170,7169] j)

/-- Both physical copies contribute to the prefix. -/
def base : Prefix := (Finset.univ : Finset (Fin 5 × Bool)).val.map (fun t => core t.1)

def ok (F : Finset Mask) := resourceFit (base + F.val)

instance (F : Finset Mask) : Decidable (ok F) := inferInstanceAs (Decidable (resourceFit _))

def pool : Finset Mask := (univ.powersetCard 4).filter fun S =>
  S ∉ base ∧ (∀ T ∈ base.toFinset, (T ∩ S).Nonempty) ∧ prefixCharge base S ≤ 5

set_option maxRecDepth 100000 in
private theorem combine {F : Finset Mask} (start : resourceFit base) (h : Admissible base F) : ok F := by
  have split (T : Mask) : prefixCharge (base + F.val) T = prefixCharge base T + ∑ S ∈ F, rowExcess T S := by
    simp [prefixCharge,Multiset.map_add]
  refine ⟨?_,?_,?_⟩
  · intro T hT
    rw [split]
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hT) with old | new
    · have left := start.1 T (Multiset.mem_toFinset.mpr old)
      have room := h.protected_budget T old
      unfold protectedRoom at room
      omega
    · exact h.self_budget T new
  · intro T ht S hs
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ht) with oldT | newT <;>
      rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hs) with oldS | newS
    · exact start.2.1 T (Multiset.mem_toFinset.mpr oldT) S (Multiset.mem_toFinset.mpr oldS)
    · exact h.hits_prefix T oldT S newS
    · simpa [inter_comm] using h.hits_prefix S oldS T newT
    · exact h.hits_future T newT S newS
  · intro i
    change (Multiset.filter (fun S => i ∈ S) (base + F.val)).card ≤ 12
    rw [Multiset.filter_add,Multiset.card_add]
    exact h.coordinate i

theorem physical_possible {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 5 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) :
    Possible ok ∅ pool 10 := by
  have cap (i : Block) := (full i).le
  have four : ∀ j, (core j).card = 4 := by decide +kernel
  obtain ⟨F,size,fit⟩ := select_admissible_masks cap cov (by decide) slots core four realizes all
  have base_eq : prefixRows B (fixedPoints slots) = base := by
    simp only [prefixRows,fixedPoints,Finset.map_val,Multiset.map_map,base]
    congr 1
    funext t
    exact realizes t.1 t.2
  rw [base_eq] at fit
  have start := resourceFit_of_good (physical_prefixGood full cov (fixedPoints_low four realizes))
  rw [base_eq] at start
  refine ⟨F,combine start fit,empty_subset _,?_,size.ge⟩
  rw [empty_union]
  intro T ht
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,fit.rank_four T ht⟩,
    fit.fresh T ht,fun S hs => fit.hits_prefix S (Multiset.mem_toFinset.mp hs) T ht,?_⟩
  have self : rowExcess T T = 3 := by simp [rowExcess,fit.rank_four T ht]
  have cost := fit.self_budget T ht
  have charge : rowExcess T T ≤ ∑ S ∈ F, rowExcess T S :=
    single_le_sum (f := rowExcess T) (fun _ _ => Nat.zero_le _) ht
  rw [self] at charge
  omega

#print axioms physical_possible
end CoverForty.FivePacking
