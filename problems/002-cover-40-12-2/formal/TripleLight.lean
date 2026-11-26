import Incidence

/-! A matched pair of low types forces both differing columns to have low load.
The three shared columns give a short inclusion count, also when one type repeats. -/
namespace CoverForty.Incidence
open Finset

/-- A rank-four point in two distinct columns allows at most six common points. -/
theorem low_common_card {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {w : Point} (lw : w ∈ low B)
    {a b : Block} (ab : a ≠ b) (wa : w ∈ B a) (wb : w ∈ B b) :
    (B a ∩ B b).card ≤ 6 := by
  let I := B a ∩ B b
  have wI : w ∈ I := mem_inter.mpr ⟨wa,wb⟩
  have step (z : Point) (hz : z ∈ I.erase w) : 1 ≤ excess B w z := by
    obtain ⟨za,zb⟩ := mem_inter.mp (mem_of_mem_erase hz)
    have sub : ({a,b} : Finset Block) ⊆ row B w ∩ row B z := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · simpa [row] using And.intro wa za
      · simpa [row] using And.intro wb zb
    have h := card_le_card sub
    rw [card_pair ab] at h
    change 2 ≤ hits B w z at h
    unfold excess
    omega
  have small := (sum_le_sum step).trans (sum_le_sum_of_subset
    (f := excess B w) (erase_subset_erase w (subset_univ I)))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem wI] at small
  change I.card - 1 ≤ ∑ y ∈ univ.erase w, excess B w y at small
  have budget := row_budget cap cov w
  have four := (mem_filter.mp lw).2
  change rank B w = 4 at four
  change I.card ≤ 6
  omega

/-- If three shared columns cover all but the points in two differing columns,
each shared pivot saves two slots, counted with its physical multiplicity. -/
theorem triple_common_lower {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x y : Point} {S : Finset Block} {a b : Block}
    (rx : row B x = insert a S) (ry : row B y = insert b S) (three : S.card = 3)
    {P : Finset Point} (pivots : ∀ i ∈ S, P ⊆ B i) :
    4 + 2 * P.card ≤ (B a ∩ B b).card := by
  let O := univ \ (B a ∩ B b)
  have cover : O ⊆ P ∪ S.biUnion (fun i => B i \ P) := by
    intro z hz
    by_cases inP : z ∈ P
    · exact mem_union_left _ inP
    apply mem_union_right
    have hit (w : Point) (i : Block) (rw : row B w = insert i S) (out : z ∉ B i) :
        ∃ j ∈ S, z ∈ B j := by
      obtain ⟨j,hj⟩ := card_pos.mp (positive_hits cov w z)
      obtain ⟨jw,jz⟩ := mem_inter.mp hj
      rw [rw] at jw
      have zz : z ∈ B j := (mem_filter.mp jz).2
      exact ⟨j,(mem_insert.mp jw).resolve_left (fun e => out (e ▸ zz)),zz⟩
    have h : ∃ j ∈ S, z ∈ B j := by
      by_cases za : z ∈ B a
      · exact hit y b ry (fun zb => (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨za,zb⟩))
      · exact hit x a rx za
    obtain ⟨j,jS,zj⟩ := h
    exact mem_biUnion.mpr ⟨j,jS,mem_sdiff.mpr ⟨zj,inP⟩⟩
  have pcap : P.card ≤ 12 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    exact (card_le_card (pivots i hi)).trans (cap i)
  have bound := (card_le_card cover).trans (card_union_le ..)
  have unionBound := (card_biUnion_le (s := S) (t := fun i => B i \ P)).trans
    (sum_le_sum (g := fun _ => 12-P.card) (fun i hi => by
      rw [card_sdiff_of_subset (pivots i hi)]
      exact Nat.sub_le_sub_right (cap i) _))
  simp only [sum_const,nsmul_eq_mul,three] at unionBound
  have split := card_sdiff_add_card_inter (univ : Finset Point) (B a ∩ B b)
  simp only [univ_inter,card_univ,Fintype.card_fin] at split
  change O.card + (B a ∩ B b).card = 40 at split
  omega

/-- Both ordinary and doubled triple matches use this inequality with two
or three pivots, giving respectively four or two low occupants per column. -/
theorem triple_light_column {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x y : Point} {S : Finset Block} {a b : Block}
    (ab : a ≠ b) (rx : row B x = insert a S) (ry : row B y = insert b S)
    (three : S.card = 3) {P : Finset Point} (pivots : ∀ i ∈ S, P ⊆ B i)
    (two : 2 ≤ P.card) :
    Disjoint (low B) (B a ∩ B b) ∧ (low B ∩ B a).card + 2 * P.card ≤ 8 ∧
      (low B ∩ B b).card + 2 * P.card ≤ 8 := by
  have h := triple_common_lower cap cov rx ry three pivots
  have dis : Disjoint (low B) (B a ∩ B b) := by
    apply disjoint_left.mpr
    intro w lw both
    obtain ⟨wa,wb⟩ := mem_inter.mp both
    have := low_common_card cap cov lw ab wa wb
    omega
  have bound (i : Block) (sub : B a ∩ B b ⊆ B i) :
      (low B ∩ B i).card + 2 * P.card ≤ 8 := by
    have d := dis.mono_left (inter_subset_left (s₂ := B i))
    have le := (card_le_card (union_subset (inter_subset_right (s₁ := low B)) sub)).trans (cap i)
    rw [card_union_of_disjoint d] at le
    omega
  exact ⟨dis,bound a inter_subset_left,bound b inter_subset_right⟩

#print axioms triple_light_column
end CoverForty.Incidence
