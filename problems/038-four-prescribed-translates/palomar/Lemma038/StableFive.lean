module

public import Lemma038.StableFiveLocal

@[expose] public section

/-! A deficit inequality from erasing two of five columns in either order.
It uses arbitrary ambient groups, with no counting measure on the group. -/

namespace AbelianFour.Stability
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G}

namespace Five

/-- Every three-element subset of five shifts occurs twice. -/
def twiceLost (S T : Finset G) (z : G) : ℕ :=
  ∑ i ∈ T, once S (T.erase i) z

omit [AddCommGroup G] in
private lemma mono (U : Finset G) (f g : G → ℕ)
    (h : ∀ i ∈ U, f i ≤ g i) : (∑ i ∈ U, f i) ≤ ∑ i ∈ U, g i := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h i (mem_insert_self i U)) (ih fun j hj => h j (mem_insert_of_mem hj))

omit [AddCommGroup G] in
private lemma swap (U V : Finset G) (f : G → G → ℕ) :
    (∑ z ∈ U, ∑ i ∈ V, f z i) = ∑ i ∈ V, ∑ z ∈ U, f z i := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert z U hz ih =>
    rw [sum_insert hz,ih]
    simp only [sum_insert hz,sum_add_distrib]

/-- If a sum has j active columns, erasing i first leaves j minus
one for an active i, and j otherwise. Sum the four-column test.
For j ≤ 2 the resulting 10-4j dominates 6-2j. -/
lemma pair_loss (n : T.card=5) (S : Finset G) (z : G) :
    6 ≤ ((columns S T z).card + (columns S T z).card) + twiceLost S T z := by
  by_cases high : 3 ≤ (columns S T z).card
  · omega
  have step (i : G) (hi : i ∈ T) : 2 + (if z-i ∈ S then 1 else 0) ≤
      (columns S T z).card + once S (T.erase i) z := by
    have h := four_loss (show (T.erase i).card=4 by rw [card_erase_of_mem hi,n]) S z
    rw [erase_cols] at h
    split
    · next yes =>
        have mem := mem_columns.mpr (show i ∈ T ∧ z-i ∈ S from ⟨hi,yes⟩)
        rw [card_erase_of_mem mem] at h
        have pos := card_pos.mpr (show (columns S T z).Nonempty from ⟨i,mem⟩)
        omega
    · next no =>
        have nm : i ∉ columns S T z := fun k => no (mem_columns.mp k).2
        rw [erase_eq_of_notMem nm] at h
        omega
  have add := mono T _ _ step
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    ← sum_filter,← card_eq_sum_ones,n] at add
  simp only [nsmul_eq_mul,Nat.cast_id] at add
  unfold twiceLost
  unfold columns at *
  omega

/-- A fixed triple misses at most the original excess. -/
lemma triple_cost (ap : Free S) (ft : Free T) {U : Finset G}
    (sub : U ⊆ T) (h : U.card = 3) :
    (∑ z ∈ sums S T, lost S U z) ≤ (sums S T).card - 2*S.card := by
  have sm : sums S U ⊆ sums S T :=
    image_mono label (product_subset_product (Subset.refl S) sub)
  have low := sum_bound S U ap (ft.subset sub) h
  have num := card_sdiff_add_card_eq_card sm
  have lift (z : G) : lost S U z = if z ∉ sums S U then 1 else 0 := by
    simp [lost]
  have eq : ((sums S T).filter fun z => z ∉ sums S U) = sums S T \ sums S U := by
    ext z; rw [mem_filter,mem_sdiff]
  simp_rw [lift]
  rw [← sum_filter,← card_eq_sum_ones,eq]
  omega

lemma once_cost (ap : Free S) (ft : Free T) {U : Finset G}
    (sub : U ⊆ T) (h : U.card = 4) :
    (∑ z ∈ sums S T, once S U z) ≤ 4*((sums S T).card - 2*S.card) := by
  unfold once
  rw [swap (sums S T) U (fun z i => lost S (U.erase i) z)]
  have step (i : G) (hi : i ∈ U) :
      (∑ z ∈ sums S T, lost S (U.erase i) z) ≤ (sums S T).card - 2*S.card := by
    apply triple_cost ap ft (fun _ h => sub (mem_of_mem_erase h))
    rw [card_erase_of_mem hi,h]
  have out := mono U _ (fun _ => (sums S T).card - 2*S.card) step
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,h] using out

lemma twice_cost (ap : Free S) (ft : Free T) (n : T.card=5) :
    (∑ z ∈ sums S T, twiceLost S T z) ≤ 20*((sums S T).card - 2*S.card) := by
  unfold twiceLost
  rw [swap (sums S T) T (fun z i => once S (T.erase i) z)]
  have step (i : G) (hi : i ∈ T) :
      (∑ z ∈ sums S T, once S (T.erase i) z) ≤ 4*((sums S T).card - 2*S.card) := by
    apply once_cost ap ft (fun _ h => mem_of_mem_erase h)
    rw [card_erase_of_mem hi,n]
  have out := mono T _ (fun _ => 4*((sums S T).card - 2*S.card)) step
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,n] at out
  omega

lemma five_exact (ap : Free S) (ft : Free T) (n : T.card=5) :
    S.card ≤ 7*((sums S T).card - 2*S.card) := by
  have point := mono (sums S T) (fun _ => 6)
    (fun z => ((columns S T z).card + (columns S T z).card) + twiceLost S T z)
    (fun z _ => pair_loss n S z)
  rw [sum_const,sum_add_distrib,sum_add_distrib,total,n] at point
  simp only [nsmul_eq_mul,Nat.cast_id] at point
  have bound := twice_cost ap ft n
  have low : 2*S.card ≤ (sums S T).card := by
    obtain ⟨U,sub,m⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    exact (sum_bound S U ap (ft.subset sub) m).trans
      (card_le_card (image_mono label (product_subset_product (Subset.refl S) sub)))
  omega

end Five

theorem five_gap (ap : Free S) (ft : Free T) (n : 5 ≤ T.card) :
    S.card ≤ 7 * ((sums S T).card - 2 * S.card) := by
  obtain ⟨U,sub,c⟩ := exists_subset_card_eq n
  have h := Five.five_exact ap (ft.subset sub) c
  have sm : sums S U ⊆ sums S T :=
    image_mono label (product_subset_product (Subset.refl S) sub)
  have := card_le_card sm
  omega

end AbelianFour.Stability
