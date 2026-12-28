module

public import Lemma040.EightMass

@[expose] public section

/-! An actual realization forces an obligation, including the correct branch
of the star and the ordinary all-remaining-high inference. -/
namespace Eight
open Column Finset
set_option autoImplicit false

variable {s : Pos} {a : Family} {U : Finset Point} {f : Fee}

theorem distinct_of_shape (ok : Eight.shape s f = true) : s.paid.Nodup := by
  simp only [Eight.shape,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.2

theorem positive_of_shape (ok : Eight.shape s f = true) : ∀ y ∈ s.paid, 4 ≤ count y := by
  simp only [Eight.shape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact fun y hy => (ok.1.2 y hy).2

private theorem pool_lows (hu : Pool s a U) :
    nLow a.row = lows s.paid + (U.filter (fun i => count (a.row i) = 4)).card := by
  have z := hu (fun x => count x == 4)
  simpa only [nLow,lows,beq_iff_eq] using z

private theorem label_lows (hu : Pool s a U) (hl : allLow s.paid = true) (j : Nat) :
    popLow a.row j = occ s.paid j +
      (U.filter (fun i => count (a.row i) = 4 ∧ (a.row i).testBit j = true)).card := by
  have e : s.paid.filter (fun x => count x == 4 && x.testBit j) =
      s.paid.filter (fun x => x.testBit j) := by
    apply List.filter_congr
    intro x hx
    rw [List.all_eq_true.mp hl x hx]
    rfl
  have z := hu (fun x => count x == 4 && x.testBit j)
  rw [e] at z
  simpa only [popLow,occ,Bool.and_eq_true,beq_iff_eq] using z

private theorem paid_low (ha : Occurs s a) (hu : Pool s a U) {i : Point}
    (hi : i ∈ U) (four : count (a.row i) = 4) : allLow s.paid = true := by
  by_contra notAll
  have eq := ha.fixed notAll
  have total := pool_lows hu
  have pos : 0 < (U.filter (fun j => count (a.row j) = 4)).card :=
    Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,four⟩⟩
  omega

private theorem paid_cap (ha : Occurs s a) (hu : Pool s a U) (ord : s.tag ≠ 9)
    {i : Point} (hi : i ∈ U) (four : count (a.row i) = 4) :
    cost (full s) (a.row i) = 0 := by
  have all := paid_low ha hu hi four
  have bound := ha.maximum
  rw [Marked,ite_eq_right ord] at bound
  rw [cost_sum _ (show (full s).length = 16 from vec_len _)]
  apply sum_eq_zero
  intro j hj
  obtain ⟨lt,hit⟩ := mem_cells.mp hj
  have z := label_lows hu all j
  have pos : 0 < (U.filter (fun t => count (a.row t) = 4 ∧ (a.row t).testBit j = true)).card :=
    Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,four,hit⟩⟩
  have b := bound.1 j lt
  have below : ¬ s.tag % 10 ≤ occ s.paid j := by omega
  rw [full,vec_at _ lt,ite_eq_right below]

private theorem no_more (hu : Pool s a U)
    (h : ¬ ∃ i ∈ U, count (a.row i) = 4) : nLow a.row = lows s.paid := by
  have e : U.filter (fun i => count (a.row i) = 4) = ∅ :=
    filter_eq_empty_iff.mpr (fun {i} hi eq => h ⟨i,hi,eq⟩)
  rw [pool_lows hu,e,card_empty,Nat.add_zero]

private theorem star_exact (hu : Pool s a U) (ok : Eight.shape s f = true) (star : s.tag = 9)
    (h : ¬ ∃ i ∈ U, count (a.row i) = 4 ∧ (a.row i).testBit 0 = true) :
    popLow a.row 0 = s.paid.length := by
  simp only [Eight.shape,Bool.and_eq_true,beq_iff_eq,star,ite_true] at ok
  have e : U.filter (fun i => count (a.row i) = 4 ∧ (a.row i).testBit 0 = true) = ∅ :=
    filter_eq_empty_iff.mpr (fun {i} hi eq => h ⟨i,hi,eq⟩)
  have f0 := List.filter_eq_self.mpr (List.all_eq_true.mp ok.2.2)
  rw [label_lows hu ok.2.1,e,card_empty,Nat.add_zero,occ,f0]

def Required (s : Pos) (f : Fee) (a : Family) : Prop :=
  ∃ x, Need s f x ∧ (s.tag < 10 → Choice s a x)

private theorem take_low (ha : Occurs s a) (hu : Pool s a U)
    {i : Point} (hi : i ∈ U) (four : count (a.row i) = 4)
    (mark : s.tag = 9 → (a.row i).testBit 0 = true)
    (pay : 10 ≤ s.tag → cheap f (a.row i)) : Required s f a := by
  obtain ⟨hit,slots⟩ := point_fit ha hu hi
  have ready : NextLow s (a.row i) := by
    refine ⟨four,paid_low ha hu hi four,slots,?_⟩
    split
    next e => exact mark e
    next h => exact paid_cap ha hu h hi four
  refine ⟨_,⟨a.bounded i,Or.inr ⟨hit,Or.inl ⟨ready,pay⟩⟩⟩,fun _ =>
    ⟨Or.inr ⟨i,rfl⟩,?_,?_⟩⟩
  · intro _ hz
    rw [hz] at four
    contradiction
  · intro
    omega

private theorem take_price (ha : Occurs s a) (hu : Pool s a U)
    (ok : Eight.shape s f = true) (ord : s.tag ≠ 9)
    (exhaust : s.tag < 10 → ¬ ∃ i ∈ U, count (a.row i) = 4) : Required s f a := by
  have price : f.q.length = 16 ∧
      dot f.q (rems s) < f.c * (rems s).sum + f.u * left s := by
    simp only [Eight.shape,Bool.and_eq_true,beq_iff_eq,ord,ite_false,
      decide_eq_true_eq,and_assoc] at ok
    obtain ⟨_,_,_,_,len,_,_,total⟩ := ok
    exact ⟨len,total⟩
  obtain ⟨i,hi,pay⟩ := underprice hu price.1 price.2
  by_cases four : count (a.row i) = 4
  · exact take_low ha hu hi four (fun h => (ord h).elim) (fun _ => pay)
  have big : 5 ≤ count (a.row i) := by have := a.large i; omega
  have small : count (a.row i) ≤ 16 := by
    rw [count_card]
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq (card_range 16))
  have lim (ht : s.tag < 10) :
      count (a.row i) + 5*(left s - 1) ≤ (rems s).sum := by
    have high (j : Point) (hj : j ∈ U) : 5 ≤ count (a.row j) := by
      have := a.large j
      have ne : count (a.row j) ≠ 4 := fun e => exhaust ht ⟨j,hj,e⟩
      omega
    have z := reserve hi (fun j => count (a.row j)) 5 high
    rw [hu.card,size_on hu] at z
    exact z
  exact ⟨a.row i,⟨a.bounded i,Or.inr ⟨(point_fit ha hu hi).1,
    Or.inr ⟨ord,big,small,pay,lim⟩⟩⟩,
    fun ht => ⟨Or.inr ⟨i,rfl⟩,fun e => (ord e).elim,fun _ => no_more hu (exhaust ht)⟩⟩

theorem force (ok : Eight.shape s f = true) (ha : Occurs s a) : Required s f a := by
  obtain ⟨U,hu⟩ := pick ha (distinct_of_shape ok)
  by_cases star : s.tag = 9
  · by_cases rem : ∃ i ∈ U, count (a.row i) = 4 ∧ (a.row i).testBit 0 = true
    · obtain ⟨i,hi,four,hm⟩ := rem
      exact take_low ha hu hi four (fun _ => hm) (by intro; omega)
    · exact ⟨0,⟨by decide,Or.inl ⟨star,rfl⟩⟩,fun _ =>
        ⟨Or.inl rfl,fun _ _ => star_exact hu ok star rem,fun bad =>
          False.elim ((by decide : ¬ 5 ≤ count 0) bad)⟩⟩
  by_cases dir : 10 ≤ s.tag
  · exact take_price ha hu ok star (fun ht => (Nat.not_lt_of_le dir ht).elim)
  by_cases rem : ∃ i ∈ U, count (a.row i) = 4
  · obtain ⟨i,hi,four⟩ := rem
    exact take_low ha hu hi four (fun e => (star e).elim) (fun h => (dir h).elim)
  exact take_price ha hu ok star (fun _ => rem)

end Eight
