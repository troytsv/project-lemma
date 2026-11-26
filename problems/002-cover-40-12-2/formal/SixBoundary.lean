import SmallCorePrefix

/-! Rank-five completion constraints for a full twenty-point low prefix. -/
namespace CoverForty.SmallCore

open Finset Incidence

def FitsFive (P : Prefix) (M : Mask) : Prop :=
  (∀ T ∈ P.toFinset, (T ∩ M).Nonempty ∧ rowExcess T M ≤ protectedRoom P T) ∧
    ∀ i ∈ M, prefixLoad P i < 12

instance (P : Prefix) (M : Mask) : Decidable (FitsFive P M) := by
  unfold FitsFive
  infer_instance

def eligibleFive (P : Prefix) : Finset Mask :=
  (univ.powersetCard 5).filter (FitsFive P)

/-- At twenty lows a high mask must exist, and every residual low charge or
underfilled coordinate must be attained by at least one eligible high mask. -/
structure BoundaryGood (P : Prefix) : Prop where
  high_exists : (eligibleFive P).Nonempty
  pays_excess : ∀ T ∈ P.toFinset, 0 < protectedRoom P T →
    ∃ M ∈ eligibleFive P, 1 < (T ∩ M).card
  fills_coordinate : ∀ i, prefixLoad P i < 12 → ∃ M ∈ eligibleFive P, i ∈ M
  avoids_coordinate : ∀ i : Block, ∃ M ∈ eligibleFive P, i ∉ M

instance (P : Prefix) : Decidable (BoundaryGood P) :=
  decidable_of_iff
    ((eligibleFive P).Nonempty ∧ (∀ T ∈ P.toFinset, 0 < protectedRoom P T →
      ∃ M ∈ eligibleFive P, 1 < (T ∩ M).card) ∧
      (∀ i, prefixLoad P i < 12 → ∃ M ∈ eligibleFive P, i ∈ M) ∧
      ∀ i : Block, ∃ M ∈ eligibleFive P, i ∉ M)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
     fun h => ⟨h.high_exists,h.pays_excess,h.fills_coordinate,h.avoids_coordinate⟩⟩

private theorem load_eq (B : Blocks) (i : Block) :
    prefixLoad (prefixRows B (low B)) i = ((low B).filter (fun x => x ∈ B i)).card := by
  rw [prefixLoad,prefixRows,Multiset.filter_map,Multiset.card_map]
  change (Multiset.filter (fun x => i ∈ row B x) (low B).val).card = _
  simp [← filter_val,row]

private theorem residual_charge {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) {x : Point} (hx : x ∈ low B) :
    protectedRoom (prefixRows B (low B)) (row B x) =
      ∑ y ∈ five B, excess B x y := by
  have budget := class_budget full cov n x
  rw [(mem_filter.mp hx).2] at budget
  have hs := class_sum B (fun T => rowExcess (row B x) T)
  simp only [nsmul_eq_mul,Nat.cast_id] at hs
  change (∑ T ∈ highTypes B, copies B T * rowExcess (row B x) T) =
    ∑ y ∈ five B, excess B x y at hs
  rw [hs] at budget
  have lowCharge : prefixCharge (prefixRows B (low B)) (row B x) =
      ∑ y ∈ low B, excess B x y := by
    rw [prefixCharge,prefixRows,Multiset.map_map]
    rfl
  rw [protectedRoom,lowCharge]
  omega

theorem physical_high_eligible {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) {y : Point} (hy : y ∈ five B) :
    row B y ∈ eligibleFive (prefixRows B (low B)) := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hy).2⟩,?_,?_⟩
  · intro T hT
    have old : T ∈ prefixRows B (low B) := Multiset.mem_toFinset.mp hT
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ low B, row B x = T := by
      simpa only [prefixRows,Multiset.mem_map,mem_val] using old
    refine ⟨card_pos.mp (positive_hits cov x y),?_⟩
    rw [residual_charge full cov n hx]
    exact single_le_sum (f := excess B x) (fun _ _ => Nat.zero_le _) hy
  · intro i hi
    let F := (low B).filter (fun x => x ∈ B i)
    have yOut : y ∉ F := by
      intro h
      have l := (mem_filter.mp (mem_filter.mp h).1).2
      have h := (mem_filter.mp hy).2
      omega
    have belongs : y ∈ B i := by simpa [row] using hi
    have sub : insert y F ⊆ B i := insert_subset belongs (by
      intro z hz
      exact (mem_filter.mp hz).2)
    have upper := card_le_card sub
    rw [card_insert_of_notMem yOut,full i] at upper
    rw [load_eq]
    change F.card < 12
    omega

theorem physical_boundary_good {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) :
    BoundaryGood (prefixRows B (low B)) := by
  obtain ⟨high20,_,partition⟩ := twenty_partition (fun i => (full i).le) cov n
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (five B).card by omega)
    exact ⟨row B y,physical_high_eligible full cov n hy⟩
  · intro T hT pos
    have old : T ∈ prefixRows B (low B) := Multiset.mem_toFinset.mp hT
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ low B, row B x = T := by
      simpa only [prefixRows,Multiset.mem_map,mem_val] using old
    rw [residual_charge full cov n hx] at pos
    by_contra! absent
    have zero (y : Point) (hy : y ∈ five B) : excess B x y = 0 := by
      have bound := absent (row B y) (physical_high_eligible full cov n hy)
      change hits B x y ≤ 1 at bound
      unfold excess
      omega
    have total : (∑ y ∈ five B, excess B x y) = 0 := by apply sum_eq_zero; exact zero
    omega
  · intro i hi
    rw [load_eq] at hi
    obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ((low B).filter (fun x => x ∈ B i)).card < (B i).card by rwa [full i])
    have hyAll : y ∈ low B ∪ five B := by rw [partition]; exact mem_univ _
    have yh : y ∈ five B := (mem_union.mp hyAll).resolve_left (fun l =>
      out (mem_filter.mpr ⟨l,hy⟩))
    exact ⟨row B y,physical_high_eligible full cov n yh,by simpa [row] using hy⟩
  · intro i
    obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card
      (show (B i).card < (five B).card by rw [full i,high20]; decide)
    exact ⟨row B y,physical_high_eligible full cov n hy,by simpa [row] using out⟩

theorem physical_boundary_of_sample {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {P : Finset Point} (sub : P ⊆ low B)
    (size : P.card = 20) (upper : (low B).card ≤ 20) :
    BoundaryGood (prefixRows B P) := by
  have eq : P = low B := eq_of_subset_of_card_le sub (by omega)
  rw [eq]
  exact physical_boundary_good full cov (eq ▸ size)

#print axioms physical_high_eligible
#print axioms physical_boundary_good

end CoverForty.SmallCore
