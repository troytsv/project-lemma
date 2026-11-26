import Incidence

open Finset
namespace CoverForty.Incidence

/-- Points other than the pivot whose only pivot block is a. -/
def anchorGroup (B : Blocks) (x : Point) (a : Block) : Finset Point :=
  (B a).filter fun z => z ≠ x ∧ row B z ∩ row B x = {a}

theorem triple_unique_difference {B : Blocks} {x y : Point}
    (hy : rank B y = 4) (hxy : hits B x y = 3) :
    ∃ b : Block, row B y \ row B x = {b} := by
  apply card_eq_one.mp
  have h := card_sdiff_add_card_inter (row B y) (row B x)
  rw [inter_comm, ← hits, hxy] at h
  change (row B y).card = 4 at hy
  omega

/-- A triple-overlap partner's sole block outside the pivot row contains the
entire group whose only pivot block is the missing anchor. -/
theorem triple_group_forced {B : Blocks} (cover : L14.CoversPairs B)
    {x y : Point} {a b : Block} (missing : a ∉ row B y)
    (residual : row B y \ row B x = {b}) : anchorGroup B x a ⊆ B b := by
  intro z hz
  have common := (mem_filter.mp hz).2.2
  have distinct : z ≠ y := by
    intro eq
    subst z
    exact missing (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩)
  obtain ⟨i, hzi, hyi⟩ := cover z y distinct
  have hir : i ∈ row B y := by simp [row, hyi]
  have outside : i ∉ row B x := by
    intro inside
    have hmem : i ∈ row B z ∩ row B x := mem_inter.mpr ⟨by simp [row, hzi], inside⟩
    rw [common, mem_singleton] at hmem
    exact missing (hmem ▸ hir)
  have hi := mem_sdiff.mpr ⟨hir, outside⟩
  rw [residual, mem_singleton] at hi
  exact hi ▸ hzi

private theorem outside_card_bound (B : Blocks) (cap : ∀ i, (B i).card ≤ 12)
    {a i : Block} {G : Finset Point} (inside : G ⊆ B a) (inBlock : G ⊆ B i) :
    (B i \ B a).card + G.card ≤ 12 := by
  have hc := card_le_card (show G ⊆ B i ∩ B a from fun _ hz =>
    mem_inter.mpr ⟨inBlock hz, inside hz⟩)
  have hs := card_sdiff_add_card_inter (B i) (B a)
  have := cap i
  omega

/-- Outside the anchor there are 28 required partners. Each other row contributes
at most eleven, and each row containing the whole group contributes at most 12-|G|. -/
theorem forced_group_partner_bound {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (full : ∀ i, (B i).card = 12)
    (cover : L14.CoversPairs B) {a : Block}
    {G : Finset Point} (ga : G ⊆ B a) {F : Finset Block}
    (outsideAnchor : a ∉ F) (forced : ∀ i ∈ F, G ⊆ B i)
    {z : Point} (hz : z ∈ G) :
    28 ≤ F.card * (12 - G.card) + (rank B z - 1 - F.card) * 11 := by
  classical
  let outside := (univ : Finset Point) \ B a
  let other := (row B z).erase a
  let R (i : Block) := B i \ B a
  have ha : a ∈ row B z := by simpa [row] using ga hz
  have outCard : outside.card = 28 := by simp [outside, card_sdiff_of_subset (subset_univ _), full]
  have contained : outside ⊆ other.biUnion R := by
    intro w hw
    have hwa := (mem_sdiff.mp hw).2
    have different : z ≠ w := fun e => hwa (e ▸ ga hz)
    obtain ⟨i, hzi, hwi⟩ := cover z w different
    have hia : i ≠ a := fun e => hwa (e ▸ hwi)
    exact mem_biUnion.mpr ⟨i, by simp [other, row, hia, hzi], mem_sdiff.mpr ⟨hwi, hwa⟩⟩
  have need := (card_le_card contained).trans card_biUnion_le
  rw [outCard] at need
  have each (i : Block) (hi : i ∈ other) : (R i).card ≤ 11 := by
    have hzi : z ∈ B i := by simpa [row] using (mem_erase.mp hi).2
    have hc := outside_card_bound B cap (G := {z})
      (singleton_subset_iff.mpr (ga hz)) (singleton_subset_iff.mpr hzi)
    simp only [card_singleton] at hc
    change (R i).card + 1 ≤ 12 at hc
    omega
  have hF : F ⊆ other := by
    intro i hi
    have hzi := forced i hi hz
    have hia : i ≠ a := fun eq => outsideAnchor (eq ▸ hi)
    simp [other, hia, row, hzi]
  have smallSum := sum_le_sum (s := other \ F) fun i hi => each i (mem_sdiff.mp hi).1
  have otherCard : other.card = rank B z - 1 := card_erase_of_mem ha
  simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hF, otherCard] at smallSum
  have eachForced (i : Block) (hi : i ∈ F) : (R i).card ≤ 12 - G.card := by
    have hc := outside_card_bound B cap ga (forced i hi)
    change (R i).card + G.card ≤ 12 at hc
    omega
  have special := sum_le_sum (s := F) fun i hi => eachForced i hi
  simp only [sum_const, nsmul_eq_mul] at special
  have split := sum_sdiff (f := fun i => (R i).card) hF
  rw [← split] at need
  exact need.trans ((Nat.add_le_add smallSum special).trans_eq (Nat.add_comm _ _))

/-- One forced block for a group of seven makes every group member high. -/
theorem large_forced_group_rank_five {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (full : ∀ i, (B i).card = 12)
    (cover : L14.CoversPairs B) {a b : Block} (hab : a ≠ b)
    {G : Finset Point} (ga : G ⊆ B a) (gb : G ⊆ B b) (large : 7 ≤ G.card)
    {z : Point} (hz : z ∈ G) : 5 ≤ rank B z := by
  have bound := forced_group_partner_bound cap full cover ga
    (F := {b}) (by simpa using hab) (fun i hi => (mem_singleton.mp hi).symm ▸ gb) hz
  simp only [card_singleton, one_mul] at bound
  omega

/-- Two distinct forced blocks for the same group of ten require rank six. -/
theorem large_twice_forced_group_rank_six {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (full : ∀ i, (B i).card = 12)
    (cover : L14.CoversPairs B) {a b c : Block} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {G : Finset Point} (ga : G ⊆ B a) (gb : G ⊆ B b) (gc : G ⊆ B c)
    (large : 10 ≤ G.card) {z : Point} (hz : z ∈ G) : 6 ≤ rank B z := by
  have hF : a ∉ ({b,c} : Finset Block) := by simp [hab, hac]
  have each (i : Block) (hi : i ∈ ({b,c} : Finset Block)) : G ⊆ B i := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have bound := forced_group_partner_bound cap full cover ga hF each hz
  have hcard : ({b,c} : Finset Block).card = 2 := by simp [hbc]
  rw [hcard] at bound
  omega

/-- The two triple partners spend four of the pivot's five excess units.
At most one other partner in any anchor can have a nonsingleton signature. -/
theorem fork_anchor_group_bound {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (full : ∀ i, (B i).card = 12)
    (cover : L14.CoversPairs B) {x y z : Point}
    (hx : rank B x = 4) (hy : hits B x y = 3) (hz : hits B x z = 3) (hyz : y ≠ z)
    {a : Block} (ha : a ∈ row B x) :
    10 ≤ (anchorGroup B x a).card +
      (if y ∈ B a then 1 else 0) + (if z ∈ B a then 1 else 0) := by
  classical
  have hxy : y ≠ x := by
    intro eq
    subst y
    simp only [hits, inter_self] at hy
    change rank B x = 3 at hy
    omega
  have hxz : z ≠ x := by
    intro eq
    subst z
    simp only [hits, inter_self] at hz
    change rank B x = 3 at hz
    omega
  let s := (univ : Finset Point).erase x
  let survivors := (s.erase y).erase z
  have yIn : y ∈ s := by simp [s, hxy]
  have zIn : z ∈ s.erase y := by simp [s, hxz, hyz.symm]
  have rankBound := row_budget cap cover x
  change (∑ w ∈ s, excess B x w) + 39 + rank B x ≤ _ at rankBound
  rw [hx, ← sum_erase_add (s := s) (f := excess B x) yIn,
    ← sum_erase_add (s := s.erase y) (f := excess B x) zIn] at rankBound
  have ey : excess B x y = 2 := by simp [excess, hy]
  have ez : excess B x z = 2 := by simp [excess, hz]
  have rest : (∑ w ∈ survivors, excess B x w) ≤ 1 := by
    change (∑ w ∈ survivors, excess B x w) + excess B x z + excess B x y + 39 + 4 ≤
      12*4 at rankBound
    omega
  let bad := ((B a).erase x).filter fun w => w ∉ anchorGroup B x a
  have badBound (w : Point) (hw : w ∈ bad) : 1 ≤ excess B x w := by
    obtain ⟨hwB, hwNot⟩ := mem_filter.mp hw
    have hwa : w ∈ B a := mem_of_mem_erase hwB
    have hwx : w ≠ x := (mem_erase.mp hwB).1
    have amin : a ∈ row B w ∩ row B x := mem_inter.mpr ⟨by simp [row, hwa], ha⟩
    have hne : row B w ∩ row B x ≠ {a} := fun e => hwNot (mem_filter.mpr ⟨hwa, hwx, e⟩)
    have hlarge : 2 ≤ (row B w ∩ row B x).card := by
      have hs : {a} ⊆ row B w ∩ row B x := singleton_subset_iff.mpr amin
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne.symm⟩)
      rw [card_singleton] at lt
      omega
    rw [excess, hits, inter_comm]
    omega
  let remainingBad := (bad.erase y).erase z
  have remSub : remainingBad ⊆ survivors := by
    intro w hw
    have wz := (mem_erase.mp hw).1
    have wy := (mem_erase.mp (mem_of_mem_erase hw)).1
    have wx := (mem_erase.mp (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hw))).1).1
    simp [survivors, s, wz, wy, wx]
  have countRest : remainingBad.card ≤ 1 := by
    calc
      remainingBad.card = ∑ _w ∈ remainingBad, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ remainingBad, excess B x w :=
        sum_le_sum fun w hw => badBound w (mem_of_mem_erase (mem_of_mem_erase hw))
      _ ≤ ∑ w ∈ survivors, excess B x w := sum_le_sum_of_subset remSub
      _ ≤ 1 := rest
  have covered : (B a).erase x ⊆ anchorGroup B x a ∪
      (remainingBad ∪ ({y,z} : Finset Point).filter fun w => w ∈ B a) := by
    intro w hw
    by_cases good : w ∈ anchorGroup B x a
    · exact mem_union_left _ good
    by_cases eqy : w = y
    · subst w
      simp [mem_of_mem_erase hw]
    by_cases eqz : w = z
    · subst w
      simp [mem_of_mem_erase hw]
    have inBad : w ∈ bad := mem_filter.mpr ⟨hw, good⟩
    exact mem_union_right _ (mem_union_left _ (by simp [remainingBad, eqy, eqz, inBad]))
  have countCover := (card_le_card covered).trans (card_union_le _ _)
  have countPartial := card_union_le (s := remainingBad)
    (t := ({y,z} : Finset Point).filter fun w => w ∈ B a)
  have anchor : x ∈ B a := by simpa [row] using ha
  rw [card_erase_of_mem anchor, full] at countCover
  have exceptions : (({y,z} : Finset Point).filter fun w => w ∈ B a).card =
      (if y ∈ B a then 1 else 0) + (if z ∈ B a then 1 else 0) := by
    by_cases hyB : y ∈ B a <;> by_cases hzB : z ∈ B a <;>
      simp [filter_insert, filter_singleton, hyz, hyB, hzB]
  omega

#print axioms triple_group_forced
#print axioms forced_group_partner_bound
#print axioms large_forced_group_rank_five
#print axioms large_twice_forced_group_rank_six
#print axioms fork_anchor_group_bound

end CoverForty.Incidence
