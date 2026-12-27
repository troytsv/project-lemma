module

public import Lemma038.FourArrows

@[expose] public section

/-! A cover by every triple of columns leaves at most two columns missing at each sum. -/
namespace AbelianFour
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G}

/-- For a sum z, each active column j determines the unique row z−j. -/
def columns (S T : Finset G) (z : G) : Finset G :=
  T.filter fun j => z-j ∈ S

lemma mem_columns {z j : G} :
    j ∈ columns S T z ↔ j ∈ T ∧ z-j ∈ S := mem_filter

lemma col_card (S T : Finset G) (z : G) :
    (columns S T z).card =
      ((S ×ˢ T).filter fun p => label p = z).card := by
  refine card_bij (fun j _ => (z-j,j)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj,hs⟩ := mem_columns.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,hj⟩,sub_add_cancel _ _⟩
  · intro i _ j _ eq
    exact congrArg Prod.snd eq
  · rintro ⟨x,j⟩ hp
    obtain ⟨p,e⟩ := mem_filter.mp hp
    obtain ⟨hx,hj⟩ := mem_product.mp p
    change x+j=z at e
    have eq : z-j=x := sub_eq_iff_eq_add.mpr e.symm
    exact ⟨j,mem_columns.mpr ⟨hj,eq.symm ▸ hx⟩,Prod.ext eq rfl⟩

lemma total (S T : Finset G) :
    ∑ z ∈ sums S T, (columns S T z).card = S.card * T.card := by
  simp_rw [col_card]
  exact (card_eq_sum_card_image label (S ×ˢ T)).symm.trans (card_product _ _)

lemma two_missing (ap : Free S) (ft : Free T) (eq : (sums S T).card = 2*S.card)
    {z : G} (hz : z ∈ sums S T) : T.card-2 ≤ (columns S T z).card := by
  have ht : (T.filter fun j => z-j ∉ S).card ≤ 2 := by
    by_contra! h
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp h
    obtain ⟨hi,si⟩ := mem_filter.mp hi
    obtain ⟨hj,sj⟩ := mem_filter.mp hj
    obtain ⟨hk,sk⟩ := mem_filter.mp hk
    let A : Finset G := {i,j,k}
    have sub : A ⊆ T := by simp [A,insert_subset_iff,hi,hj,hk]
    have three : A.card=3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
    have cover : sums S A = sums S T := by
      apply eq_of_subset_of_card_le (image_mono label (product_subset_product (Subset.refl S) sub))
      rw [eq]
      exact AbelianTriple.sum_bound S A ap (ft.subset sub) three
    obtain ⟨x,hx,l,hl,e⟩ := mem_sums.mp (cover.symm ▸ hz : z ∈ sums S A)
    have live : z-l ∈ S := by rwa [sub_eq_iff_eq_add.mpr e.symm]
    simp only [A,mem_insert,mem_singleton] at hl
    rcases hl with h|h|h <;> subst l
    · exact si live
    · exact sj live
    · exact sk live
  have count := card_filter_add_card_filter_not (s := T) (fun j => z-j ∈ S)
  unfold columns
  omega

omit [AddCommGroup G] in
private lemma lower_sum (A : Finset G) (f : G → ℕ) (k : ℕ)
    (low : ∀ z ∈ A, k ≤ f z) : A.card*k ≤ ∑ z ∈ A, f z := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx,card_insert_of_notMem hx, Nat.succ_mul]
    have ax := low x (mem_insert_self x A)
    have rest := ih fun z hz => low z (mem_insert_of_mem hz)
    omega

theorem equality_size (ap : Free S) (ft : Free T) (ne : S.Nonempty)
    (eq : (sums S T).card = 2*S.card) : T.card ≤ 4 := by
  have h := lower_sum (sums S T) (fun z => (columns S T z).card) (T.card-2)
    (fun _ hz => two_missing ap ft eq hz)
  rw [total,eq,Nat.mul_comm 2 S.card,Nat.mul_assoc] at h
  have := Nat.le_of_mul_le_mul_left h (card_pos.mpr ne)
  omega

theorem above_four (ap : Free S) (ft : Free T) (ne : S.Nonempty)
    (many : 5 ≤ T.card) : 2*S.card < (sums S T).card := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < T.card by omega)
  let A : Finset G := {i,j,k}
  have sub : A ⊆ T := by simp [A,insert_subset_iff,hi,hj,hk]
  have three : A.card=3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  have mono : sums S A ⊆ sums S T := image_mono label (product_subset_product (Subset.refl S) sub)
  have low := (AbelianTriple.sum_bound S A ap (ft.subset sub) three).trans (card_le_card mono)
  by_contra! h
  have := equality_size ap ft ne (le_antisymm h low)
  omega

theorem twice (ap : Free S) (ft : Free T) (n : T.card = 4)
    (eq : (sums S T).card = 2*S.card) {z : G} (hz : z ∈ sums S T) :
    (columns S T z).card = 2 := by
  have low (t) (ht : t ∈ sums S T) : 2 ≤ (columns S T t).card := by
    simpa only [n] using two_missing ap ft eq ht
  have rest := lower_sum ((sums S T).erase z) (fun t => (columns S T t).card) 2
    (fun t ht => low t (mem_of_mem_erase ht))
  rw [card_erase_of_mem hz,eq] at rest
  have split := (add_sum_erase (sums S T) (fun t => (columns S T t).card) hz).trans (total S T)
  rw [n] at split
  have := low z hz
  omega

theorem one_out (ap : Free S) (ft : Free T) (n : T.card = 4)
    (eq : (sums S T).card = 2*S.card) : OneOut S T := by
  intro x hx i hi
  have hz : x+i ∈ sums S T := mem_sums.mpr ⟨x,hx,i,hi,rfl⟩
  have self : i ∈ columns S T (x+i) :=
    mem_columns.mpr ⟨hi,by simpa only [add_sub_cancel_right] using hx⟩
  have hc : ((columns S T (x+i)).erase i).card = 1 := by
    rw [card_erase_of_mem self, twice ap ft n eq hz]
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  have mem (k : G) : (k ∈ T ∧ k ≠ i ∧ x+(i-k) ∈ S) ↔ k = j := by
    have h := congrArg (fun U : Finset G => k ∈ U) hj
    simp only [mem_erase,mem_columns,mem_singleton,add_sub_assoc] at h
    rw [← h]
    tauto
  exact ⟨j,(mem j).mpr rfl,fun k hk => (mem k).mp hk⟩

end AbelianFour
