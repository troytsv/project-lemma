import HighClasses
import ProfileChecker

/-! Physical row budgets and the finite choices used by profile certificates. -/
namespace CoverForty.Incidence

open Finset

def unsaturatedTypes (B : Blocks) :=
  (highTypes B).filter fun T => copies B T < 5

def mixedExcess (B : Blocks) (T : Finset Block) :=
  ∑ x ∈ low B, rowExcess T (row B x)

def classCapacity (m : ℕ) := 20 - 4 * m

theorem rowExcess_comm (T S : Finset Block) : rowExcess T S = rowExcess S T := by
  simp [rowExcess, inter_comm]

theorem unsaturated_budget {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20)
    {T : Finset Block} (ht : T ∈ unsaturatedTypes B) :
    mixedExcess B T +
      (∑ S ∈ (unsaturatedTypes B).erase T, copies B S * rowExcess T S) =
        classCapacity (copies B T) := by
  obtain ⟨htHigh,htSmall⟩ := mem_filter.mp ht
  have budget := high_residual_budget full cov n htHigh
  have sub : (unsaturatedTypes B).erase T ⊆ (highTypes B).erase T := by
    exact erase_subset_erase _ (filter_subset _ _)
  have eq : ∑ S ∈ (unsaturatedTypes B).erase T, copies B S * rowExcess T S =
      ∑ S ∈ (highTypes B).erase T, copies B S * rowExcess T S := by
    apply sum_subset sub
    intro S hs out
    obtain ⟨ne,hHigh⟩ := mem_erase.mp hs
    have size := (class_bounds (fun i => (full i).le) cov hHigh).2.2
    have sat : copies B S = 5 := by
      by_contra h
      exact out (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hHigh,by omega⟩⟩)
    have c := other_class_cost full cov n hHigh htHigh ne.symm
    rw [sat,rowExcess_comm S T] at c
    have pos := (class_bounds (fun i => (full i).le) cov htHigh).2.1
    have zero : copies B T * rowExcess T S = 0 := by omega
    simp [((Nat.mul_eq_zero.mp zero).resolve_left (by omega))]
  rw [eq]
  unfold classCapacity mixedExcess
  omega

theorem unsaturated_pair_bounds {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20)
    {T S : Finset Block} (ht : T ∈ unsaturatedTypes B) (hs : S ∈ unsaturatedTypes B)
    (ne : S ≠ T) :
    rowExcess T S ≤ 3 ∧
    copies B S * rowExcess T S ≤ classCapacity (copies B T) ∧
    copies B T * rowExcess T S ≤ classCapacity (copies B S) := by
  have hT := (mem_filter.mp ht).1
  have hS := (mem_filter.mp hs).1
  have rT := (class_bounds (fun i => (full i).le) cov hT).1
  have rS := (class_bounds (fun i => (full i).le) cov hS).1
  have cap := other_class_cost full cov n hT hS ne
  have cap' := other_class_cost full cov n hS hT ne.symm
  rw [rowExcess_comm S T] at cap'
  refine ⟨?_, by unfold classCapacity; omega, by unfold classCapacity; omega⟩
  unfold rowExcess
  have bound := card_le_card (inter_subset_left (s₁ := T) (s₂ := S))
  by_contra! gt
  have eqT : T ∩ S = T := eq_of_subset_of_card_le inter_subset_left (by omega)
  have eqS : T ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ne (eqS.symm.trans eqT)

/-- A signed row transfer cancels when summed over all ordered pairs. -/
theorem sum_antisymm_erase {α M : Type*} [DecidableEq α] [AddCommGroup M]
    (s : Finset α) (f : α → α → M) (swap : ∀ a b, f b a = - f a b) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have expand (x : α) (hx : x ∈ s) :
        ∑ y ∈ (insert a s).erase x, f x y = f x a + ∑ y ∈ s.erase x, f x y := by
      have ne : a ≠ x := fun eq => ha (eq.symm ▸ hx)
      rw [erase_insert_of_ne ne, sum_insert (by simp [ha])]
    rw [sum_insert ha, erase_insert ha, sum_congr rfl expand, sum_add_distrib, ih]
    simp_rw [swap a]
    simp

noncomputable def profileSizes (B : Blocks) := (highTypes B).toList.map (copies B)

noncomputable def unsaturatedSizes (B : Blocks) := (unsaturatedTypes B).toList.map (copies B)

theorem profileSizes_mass {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) :
    (profileSizes B).sum = 20 := by
  rw [profileSizes, sum_map_toList, high_partition_mass, (twenty_partition cap cov n).1]

theorem profileSizes_bounds {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {m : ℕ} (hm : m ∈ profileSizes B) : 1 ≤ m ∧ m ≤ 5 := by
  obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hm
  exact (class_bounds cap cov (mem_toList.mp ht)).2

theorem profileSizes_count (B : Blocks) (m : ℕ) :
    (profileSizes B).count m = ((highTypes B).filter (fun T => copies B T = m)).card := by
  rw [← Multiset.coe_count, profileSizes, ← Multiset.map_coe, coe_toList, Multiset.count_map]
  simp only [Finset.card, filter_val]
  congr 2
  funext T
  exact propext eq_comm

theorem unsaturatedSizes_perm {B : Blocks} {sizes : List ℕ}
    (h : sizes.Perm (profileSizes B)) :
    (ProfileChecker.unsaturated sizes).Perm (unsaturatedSizes B) := by
  apply (h.filter _).trans
  apply Multiset.coe_eq_coe.mp
  unfold profileSizes unsaturatedSizes unsaturatedTypes
  rw [← Multiset.filter_coe, ← Multiset.map_coe, coe_toList, Multiset.filter_map]
  rw [← Multiset.map_coe, coe_toList]
  rfl

/-- Keep the copies in an arbitrary numerical order, with just the chosen physical class removed. -/
theorem physical_other_rows {B : Blocks} {T : Finset Block} (ht : T ∈ unsaturatedTypes B)
    {sizes : List ℕ} (h : sizes.Perm (unsaturatedSizes B)) :
    ∃ rows : List (Finset Block),
      rows.map (copies B) = sizes.erase (copies B T) ∧
        rows.Perm ((unsaturatedTypes B).erase T).toList := by
  have erasePerm : ((unsaturatedSizes B).erase (copies B T)).Perm
      (((unsaturatedTypes B).erase T).toList.map (copies B)) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_erase, unsaturatedSizes, ← Multiset.map_coe, coe_toList]
    rw [← Multiset.map_coe, coe_toList, erase_val, Multiset.map_erase_of_mem _ _ ht]
  have p := (h.erase (copies B T)).trans erasePerm
  have rel := congrFun (congrFun (List.eq_map_comp_perm (copies B))
    (sizes.erase (copies B T))) ((unsaturatedTypes B).erase T).toList
  obtain ⟨rows, e, perm⟩ := Eq.mpr rel p
  exact ⟨rows,e.symm,perm⟩

/-- List summation retains one term per physical type, even when sizes coincide. -/
theorem unsaturated_sum_by_size {M : Type*} [AddCommMonoid M] {B : Blocks}
    {sizes : List ℕ} (h : sizes.Perm (unsaturatedSizes B)) (f : ℕ → M) :
    ∑ T ∈ unsaturatedTypes B, f (copies B T) = (sizes.map f).sum := by
  rw [(h.map f).sum_eq, unsaturatedSizes, List.map_map, sum_map_toList]
  rfl

open ProfileChecker

private theorem rowSelection_of_rows (B : Blocks) (T : Finset Block)
    (k : ℕ) (W : ℕ → ℚ) (tr : ℚ) (rows : List (Finset Block))
    (hc : ∀ S ∈ rows, rowExcess T S ≤ cap (copies B T) (copies B S)) :
    RowSelection k (copies B T) W tr (rows.map (copies B))
      (rows.map (fun S => copies B S * rowExcess T S)).sum
      (rows.map (fun S => rowGain k (copies B T) (copies B S) (rowExcess T S) W tr)).sum := by
  induction rows with
  | nil => exact .nil
  | cons S rest ih =>
    exact .cons (hc S (by simp)) (ih (fun A ha => hc A (List.mem_cons_of_mem _ ha)))

private def pairEnergy (B : Blocks) (k : ℕ) (W : ℕ → ℚ) (T S : Finset Block) : ℚ :=
  W (copies B T) * W (copies B S) * ((rowExcess T S : ℚ) - highShift k)^2

private def transferCost (B : Blocks) (tr : ℚ) (T S : Finset Block) : ℚ :=
  direction (copies B T) (copies B S) * tr * rowExcess T S

private theorem direction_swap (m n : ℕ) : direction n m = - direction m n := by
  unfold direction
  split_ifs <;> simp_all

private theorem transfer_cancels (B : Blocks) (tr : ℚ) :
    ∑ T ∈ unsaturatedTypes B, ∑ S ∈ (unsaturatedTypes B).erase T,
      transferCost B tr T S = 0 := by
  apply sum_antisymm_erase
  intro T S
  rw [transferCost, direction_swap, rowExcess_comm S T]
  simp [transferCost]

private theorem physical_rowBound_single {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) {scale k : ℕ}
    (scalePos : 0 < scale) {sizes : List ℕ} (hsizes : sizes.Perm (unsaturatedSizes B))
    (W : ℕ → ℚ) (tr : ℚ) {T : Finset Block} (ht : T ∈ unsaturatedTypes B) :
    slack k (copies B T) (W (copies B T)) * mixedExcess B T +
      (∑ S ∈ (unsaturatedTypes B).erase T, (pairEnergy B k W T S + transferCost B tr T S)) ≤
      rowBound scale k (copies B T) (sizes.erase (copies B T)) W tr := by
  obtain ⟨rows, hmap, hp⟩ := physical_other_rows ht hsizes
  have options (S : Finset Block) (hs : S ∈ rows) :
      rowExcess T S ≤ cap (copies B T) (copies B S) := by
    obtain ⟨hne,hS⟩ := mem_erase.mp (mem_toList.mp (hp.mem_iff.mp hs))
    obtain ⟨bound,_,other⟩ := unsaturated_pair_bounds full cov n ht hS hne
    have pos := (class_bounds (fun i => (full i).le) cov (mem_filter.mp ht).1).2.1
    apply le_min bound
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [rowBudget,classCapacity,mul_comm] using other)
  have selection := rowSelection_of_rows B T k W tr rows options
  rw [hmap, (hp.map _).sum_eq, sum_map_toList, (hp.map _).sum_eq, sum_map_toList] at selection
  have budget := unsaturated_budget full cov n ht
  change mixedExcess B T +
    (∑ S ∈ (unsaturatedTypes B).erase T, copies B S * rowExcess T S) =
      rowBudget (copies B T) at budget
  have fit : (∑ S ∈ (unsaturatedTypes B).erase T, copies B S * rowExcess T S) ≤
      rowBudget (copies B T) := by omega
  have upper := rowBound_sound scalePos selection fit
  have decompose :
      (∑ S ∈ (unsaturatedTypes B).erase T,
        rowGain k (copies B T) (copies B S) (rowExcess T S) W tr) =
        (∑ S ∈ (unsaturatedTypes B).erase T, (pairEnergy B k W T S + transferCost B tr T S)) -
          slack k (copies B T) (W (copies B T)) *
            ↑(∑ S ∈ (unsaturatedTypes B).erase T, copies B S * rowExcess T S) := by
    simp only [rowGain,pairEnergy,transferCost,sum_sub_distrib, Nat.cast_sum,mul_sum]
  rw [decompose, ← budget, Nat.cast_add, mul_add] at upper
  linarith

/-- The numerical knapsack bounds all physical rows in the profile. -/
theorem physical_rowBound {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) {scale k : ℕ}
    (scalePos : 0 < scale) {sizes : List ℕ} (hsizes : sizes.Perm (unsaturatedSizes B))
    (W : ℕ → ℚ) (tr : ℚ) :
    (∑ T ∈ unsaturatedTypes B,
      (slack k (copies B T) (W (copies B T)) * mixedExcess B T +
        (∑ S ∈ (unsaturatedTypes B).erase T,
          W (copies B T) * W (copies B S) * ((rowExcess T S : ℚ) - highShift k)^2))) ≤
      (sizes.map (fun m => rowBound scale k m (sizes.erase m) W tr)).sum := by
  have upper := sum_le_sum (s := unsaturatedTypes B)
    (fun T ht => physical_rowBound_single full cov n (k := k) scalePos hsizes W tr ht)
  rw [unsaturated_sum_by_size hsizes (fun m => rowBound scale k m (sizes.erase m) W tr)] at upper
  simp only [sum_add_distrib, transfer_cancels, add_zero, pairEnergy] at upper
  simpa only [sum_add_distrib] using upper

#print axioms physical_rowBound

end CoverForty.Incidence

