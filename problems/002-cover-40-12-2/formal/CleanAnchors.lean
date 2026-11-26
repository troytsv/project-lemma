import ElevenCore

/-! Two doubled rank-four rows leave all but four of the singleton lows clean. -/
namespace CoverForty.Incidence

open Finset

noncomputable def duplicatedLow (B : Blocks) : Finset Point := by
  classical
  exact (low B).filter fun x => row B x ∈ ElevenCore.doubledTypes B

structure CleanAnchorData (B : Blocks) where
  A : Finset Block
  E : Finset Block
  p : Point
  p' : Point
  q : Point
  q' : Point
  C : Finset Point
  A_card : A.card = 4
  E_card : E.card = 4
  distinct : A ≠ E
  p_ne : p ≠ p'
  q_ne : q ≠ q'
  p_row : row B p = A
  p'_row : row B p' = A
  q_row : row B q = E
  q'_row : row B q' = E
  linear : (A ∩ E).card = 1
  doubled_exact : ElevenCore.doubledTypes B = {A, E}
  duplicated_exact : duplicatedLow B = {p, p'} ∪ {q, q'}
  duplicated_card : (duplicatedLow B).card = 4
  clean_iff : ∀ x, x ∈ C ↔ x ∈ low B ∧ x ∉ duplicatedLow B ∧
    (A ∩ row B x).card = 1 ∧ (E ∩ row B x).card = 1
  clean_sub : C ⊆ low B
  singleton : ∀ x ∈ C, ∀ y, row B y = row B x → y = x
  unit_hits : ∀ x ∈ C, (A ∩ row B x).card = 1 ∧ (E ∩ row B x).card = 1
  singleton_bad : ((low B \ duplicatedLow B) \ C).card ≤ 4
  size : (low B).card ≤ C.card + 8

private theorem doubled_fiber {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {p p' : Point} {T : Finset Block}
    (hp : row B p = T) (hp' : row B p' = T) (hpne : p ≠ p') (ht : T.card = 4) :
    (univ.filter fun x => row B x = T) = {p, p'} := by
  have rp : rank B p = 4 := by simp [rank,hp,ht]
  have bound := multiplicity_le_two cap cov p rp
  rw [hp] at bound
  have two : ({p, p'} : Finset Point).card = 2 := by simp [hpne]
  symm
  apply eq_of_subset_of_card_le _ (by omega)
  simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
  exact ⟨hp,hp'⟩

theorem anchor_exception_count {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {p p' : Point} (rp : rank B p = 4) (ne : p ≠ p')
    (same : row B p' = row B p) {S : Finset Point} (out : p ∉ S) (out' : p' ∉ S) :
    (S.filter fun z => hits B p z ≠ 1).card ≤ 2 := by
  let F := S.filter fun z => hits B p z ≠ 1
  have cost : F.card ≤ ∑ z ∈ F, excess B p z := by
    simpa using (sum_le_sum (s := F) (f := fun _ => (1 : ℕ)) (fun z hz => by
      have pos := positive_hits cov p z
      have hn := (mem_filter.mp hz).2
      unfold excess
      omega))
  have pout : p' ∉ F := fun h => out' (mem_filter.mp h).1
  have sub : insert p' F ⊆ univ.erase p := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    · exact mem_erase.mpr ⟨fun eq => out (eq ▸ (mem_filter.mp hz).1),mem_univ _⟩
  have bound := sum_le_sum_of_subset (f := excess B p) sub
  have self : excess B p p' = 3 := by
    change (row B p).card = 4 at rp
    simp [excess,hits,same,rp]
  rw [sum_insert pout,self] at bound
  have all := row_budget cap cov p
  change F.card ≤ 2
  omega

theorem two_clean_anchors {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (two : (ElevenCore.doubledTypes B).card = 2) :
    Nonempty (CleanAnchorData B) := by
  classical
  have cap (i : Block) := (full i).le
  obtain ⟨A,E,ne,types⟩ := card_eq_two.mp two
  have memA : A ∈ ElevenCore.doubledTypes B := by simp [types]
  have memE : E ∈ ElevenCore.doubledTypes B := by simp [types]
  obtain ⟨aCard,p,p',pNe,pRow,p'Row⟩ := ElevenCore.mem_doubledTypes.mp memA
  obtain ⟨eCard,q,q',qNe,qRow,q'Row⟩ := ElevenCore.mem_doubledTypes.mp memE
  have rp : rank B p = 4 := by simp [rank,pRow,aCard]
  have rq : rank B q = 4 := by simp [rank,qRow,eCard]
  have line := doubled_rank_four_linear cap cov p p' q q' rp rq pNe qNe
    (p'Row.trans pRow.symm) (q'Row.trans qRow.symm) (by simpa [pRow,qRow] using ne)
  have linear : (A ∩ E).card = 1 := by simpa [hits,pRow,qRow] using line
  have fa := doubled_fiber cap cov pRow p'Row pNe aCard
  have fe := doubled_fiber cap cov qRow q'Row qNe eCard
  have physical : duplicatedLow B = {p,p'} ∪ {q,q'} := by
    ext x
    simp only [duplicatedLow, mem_filter, types, mem_insert, mem_singleton, mem_union]
    constructor
    · rintro ⟨_,h | h⟩
      · left
        have m : x ∈ univ.filter (fun y => row B y = A) := by simp [h]
        rw [fa] at m
        simpa only [mem_insert,mem_singleton] using m
      · right
        have m : x ∈ univ.filter (fun y => row B y = E) := by simp [h]
        rw [fe] at m
        simpa only [mem_insert,mem_singleton] using m
    · intro h
      rcases h with (rfl | rfl) | (rfl | rfl)
      · exact ⟨by simp [low,rp], Or.inl pRow⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, by change (row B _).card = 4; rw [p'Row,aCard]⟩,
          Or.inl p'Row⟩
      · exact ⟨by simp [low,rq], Or.inr qRow⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, by change (row B _).card = 4; rw [q'Row,eCard]⟩,
          Or.inr q'Row⟩
  have dis : Disjoint ({p,p'} : Finset Point) {q,q'} := by
    rw [← fa, ← fe]
    apply disjoint_left.mpr
    intro x h h'
    exact ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  have dupcard : (duplicatedLow B).card = 4 := by
    rw [physical,card_union_of_disjoint dis]
    simp [pNe,qNe]
  let S := low B \ duplicatedLow B
  let C := S.filter fun x => (A ∩ row B x).card = 1 ∧ (E ∩ row B x).card = 1
  have clean (x : Point) : x ∈ C ↔ x ∈ low B ∧ x ∉ duplicatedLow B ∧
      (A ∩ row B x).card = 1 ∧ (E ∩ row B x).card = 1 := by
    simp only [C,S,mem_filter,mem_sdiff,and_assoc]
  have singles (x : Point) (hx : x ∈ C) (y : Point) (eq : row B y = row B x) : y = x := by
    obtain ⟨xl,xOut,_⟩ := (clean x).mp hx
    by_contra ne'
    have m : row B x ∈ ElevenCore.doubledTypes B := ElevenCore.mem_doubledTypes.mpr
      ⟨(mem_filter.mp xl).2,y,x,ne',eq,rfl⟩
    exact xOut (mem_filter.mpr ⟨xl,m⟩)
  have outP : p ∉ S := by simp [S,physical]
  have outP' : p' ∉ S := by simp [S,physical]
  have outQ : q ∉ S := by simp [S,physical]
  have outQ' : q' ∉ S := by simp [S,physical]
  have left := anchor_exception_count cap cov rp pNe (p'Row.trans pRow.symm) outP outP'
  have right := anchor_exception_count cap cov rq qNe (q'Row.trans qRow.symm) outQ outQ'
  have badSub : S \ C ⊆ (S.filter fun x => hits B p x ≠ 1) ∪
      (S.filter fun x => hits B q x ≠ 1) := by
    intro x hx
    obtain ⟨xs,xc⟩ := mem_sdiff.mp hx
    apply mem_union.mpr
    by_cases h : hits B p x = 1
    · right
      refine mem_filter.mpr ⟨xs,?_⟩
      intro h'
      exact xc (mem_filter.mpr ⟨xs,by simpa [hits,pRow,qRow] using And.intro h h'⟩)
    · exact Or.inl (mem_filter.mpr ⟨xs,h⟩)
  have bound := (card_le_card badSub).trans (card_union_le _ _)
  have small : (S \ C).card ≤ 4 := by omega
  have csub : C ⊆ S := filter_subset _ _
  have all := card_sdiff_add_card_eq_card csub
  have dupsub : duplicatedLow B ⊆ low B := filter_subset _ _
  have all' := card_sdiff_add_card_eq_card dupsub
  change S.card + (duplicatedLow B).card = (low B).card at all'
  exact ⟨{
    A := A, E := E, p := p, p' := p', q := q, q' := q', C := C
    A_card := aCard, E_card := eCard, distinct := ne, p_ne := pNe, q_ne := qNe
    p_row := pRow, p'_row := p'Row, q_row := qRow, q'_row := q'Row, linear := linear
    doubled_exact := types, duplicated_exact := physical, duplicated_card := dupcard
    clean_iff := clean, clean_sub := csub.trans sdiff_subset, singleton := singles
    unit_hits := fun x hx => ((clean x).mp hx).2.2
    singleton_bad := small
    size := by omega }⟩

#print axioms two_clean_anchors

end CoverForty.Incidence
