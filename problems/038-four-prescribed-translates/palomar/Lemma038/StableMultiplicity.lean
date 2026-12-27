module

public import Lemma038.FourCounts

@[expose] public section

/-! Multiplicities of sums from four prescribed shifts. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G}

/-- Distinct sums occurring in exactly r columns. -/
def layer (S T : Finset G) (r : ℕ) : Finset G :=
  (sums S T).filter fun z => (columns S T z).card = r

omit [AddCommGroup G] in
lemma cover_card (A : Finset G) (F : G → Finset G) (k : ℕ)
    (bound : ∀ i ∈ A, (F i).card ≤ k) : (A.biUnion F).card ≤ A.card * k := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have first := bound i (mem_insert_self i A)
    have rest := ih fun _ hj => bound _ (mem_insert_of_mem hj)
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    exact (card_union_le _ _).trans (by omega)

/- A sum of multiplicity d contributes at least two incidences, allowing
   one credit at d = 1 and reserving one extra incidence at d = 3. -/
private lemma balance (A : Finset G) (sub : A ⊆ sums S T) :
    2 * A.card + (A.filter fun z => (columns S T z).card = 3).card ≤
    (∑ z ∈ A, (columns S T z).card) + (A.filter fun z => (columns S T z).card = 1).card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert z A hz ih =>
    have rest := ih (fun _ hy => sub (mem_insert_of_mem hy))
    obtain ⟨x,hx,i,hi,e⟩ := mem_sums.mp (sub (mem_insert_self z A))
    have pos : 0 < (columns S T z).card := by
      apply card_pos.mpr
      exact ⟨i, mem_columns.mpr ⟨hi, by rwa [sub_eq_iff_eq_add.mpr e.symm]⟩⟩
    have inc (r : ℕ) :
        ((insert z A).filter fun y => (columns S T y).card = r).card =
        (A.filter fun y => (columns S T y).card = r).card +
          (if (columns S T z).card = r then 1 else 0) := by
      have h : z ∉ A.filter fun y => (columns S T y).card = r :=
        fun hz' => hz (mem_filter.mp hz').1
      rw [filter_insert]
      by_cases p : (columns S T z).card = r
      · simp only [p, ↓reduceIte, card_insert_of_notMem h]
      · simp only [p, ↓reduceIte, Nat.add_zero]
    rw [inc 3, inc 1, sum_insert hz, card_insert_of_notMem hz]
    split <;> split <;> omega

/-- Erasing a shift costs at most the excess above the triple bound.
Each singleton is lost in one of the four erasures. Counting incidences
then bounds the number of sums of multiplicity three. -/
theorem budgets (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (layer S T 1).card ≤ 4 * ((sums S T).card - 2 * S.card) ∧
    (layer S T 3).card ≤ 2 * ((sums S T).card - 2 * S.card) := by
  let lost (i : G) := sums S T \ sums S (T.erase i)
  have deletion (i : G) (hi : i ∈ T) : 2 * S.card + (lost i).card ≤ (sums S T).card := by
    have sub : sums S (T.erase i) ⊆ sums S T :=
      image_mono label (product_subset_product (Subset.refl S) (erase_subset _ _))
    have three : (T.erase i).card = 3 := by rw [card_erase_of_mem hi, n]
    have low := AbelianTriple.sum_bound S _ ap (ft.subset (erase_subset i T)) three
    unfold lost
    have size := card_sdiff_add_card_eq_card sub
    omega
  have loss (i : G) (hi : i ∈ T) : (lost i).card ≤ (sums S T).card - 2 * S.card := by
    have := deletion i hi
    omega
  have cover : layer S T 1 ⊆ T.biUnion lost := by
    intro z h
    obtain ⟨hz,hc⟩ := mem_filter.mp h
    obtain ⟨i,sole⟩ := card_eq_one.mp hc
    have live : i ∈ columns S T z := by rw [sole]; exact mem_singleton_self _
    refine mem_biUnion.mpr ⟨i, (mem_columns.mp live).1, mem_sdiff.mpr ⟨hz, ?_⟩⟩
    intro after
    obtain ⟨x,hx,j,hj,e⟩ := mem_sums.mp after
    have hit : j ∈ columns S T z :=
      mem_columns.mpr ⟨mem_of_mem_erase hj, by rwa [sub_eq_iff_eq_add.mpr e.symm]⟩
    rw [sole] at hit
    exact (mem_erase.mp hj).1 (mem_singleton.mp hit)
  have one := (card_le_card cover).trans (cover_card T lost _ loss)
  rw [n] at one
  refine ⟨one, ?_⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have low := deletion i hi
  have b := balance (S := S) (T := T) (sums S T) (Subset.refl (sums S T))
  rw [total, n] at b
  unfold layer at one ⊢
  omega

theorem odd_bound (ap : Free S) (ft : Free T) (n : T.card = 4) :
    ((sums S T).filter fun z => (columns S T z).card = 1).card +
    ((sums S T).filter fun z => (columns S T z).card = 3).card ≤
    6 * ((sums S T).card - 2 * S.card) := by
  obtain ⟨h₁,h₃⟩ := budgets ap ft n
  unfold layer at h₁ h₃
  omega

end AbelianFour.Stability
