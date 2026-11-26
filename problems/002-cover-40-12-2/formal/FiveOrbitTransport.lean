import FiveOrbit

namespace CoverForty.FiveOrbit
open Finset

def cell (L : Lines) (s : Pattern) : Finset Coord :=
  univ.filter fun c => columnPattern L c = s

private theorem shared_injOn (L : Lines)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    Set.InjOn (columnPattern L) {c | 2 ≤ (columnPattern L c).card} := by
  intro a ha b _ same
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp ha
  have aIn : a ∈ L i ∩ L j := by simp [(mem_columnPattern ..).mp hi, (mem_columnPattern ..).mp hj]
  have bIn : b ∈ L i ∩ L j := by
    rw [same] at hi hj
    simp [(mem_columnPattern ..).mp hi, (mem_columnPattern ..).mp hj]
  exact card_le_one.mp (linear i j ne).le _ aIn _ bIn

private theorem multi_cell_card (L : Lines)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1)
    (s : Pattern) (big : 2 ≤ s.card) :
    (cell L s).card = if s ∈ shared L then 1 else 0 := by
  have multi (c : Coord) (hc : c ∈ cell L s) : 2 ≤ (columnPattern L c).card := by
    simpa [cell] using (show 2 ≤ (columnPattern L c).card from
      (mem_filter.mp hc).2.symm ▸ big)
  have one : (cell L s).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact shared_injOn L linear (multi a ha) (multi b hb)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  by_cases h : s ∈ shared L
  · obtain ⟨c,_,eq⟩ := mem_image.mp h
    have pos : 0 < (cell L s).card := card_pos.mpr ⟨c,by simp [cell,eq]⟩
    simp [h,show (cell L s).card = 1 by omega]
  · have empty : cell L s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact h (mem_image.mpr ⟨c,by simp [multi c hc], (mem_filter.mp hc).2⟩)
    simp [h,empty]

private theorem single_cell_card (L : Lines) (i : Line) (size : ∀ i, (L i).card = 4)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    (cell L {i}).card + ((shared L).filter fun s => i ∈ s).card = 4 := by
  let multi (c : Coord) := 2 ≤ (columnPattern L c).card
  have imageEq : ((L i).filter multi).image (columnPattern L) =
      (shared L).filter (fun s => i ∈ s) := by
    ext s
    simp only [shared,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨c,⟨hi,hm⟩,rfl⟩
      exact ⟨⟨c,hm,rfl⟩,(mem_columnPattern ..).mpr hi⟩
    · rintro ⟨⟨c,hm,rfl⟩,hi⟩
      exact ⟨c,⟨(mem_columnPattern ..).mp hi,hm⟩,rfl⟩
  have pointEq : (L i).filter (fun c => ¬ multi c) = cell L {i} := by
    ext c
    simp only [cell,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hi,small⟩
      have hi' := (mem_columnPattern L c i).mpr hi
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hi')
      rw [card_singleton]
      dsimp only [multi] at small
      omega
    · intro eq
      rw [← mem_columnPattern]
      simp [multi,eq]
  have sum := card_filter_add_card_filter_not (s := L i) multi
  rw [pointEq,size i] at sum
  rw [← imageEq,card_image_of_injOn]
  · omega
  · intro a ha b hb eq
    exact shared_injOn L linear (mem_filter.mp ha).2 (mem_filter.mp hb).2 eq

theorem shared_cells_agree {L R : Lines} (h : shared L = shared R)
    (lSize : ∀ i, (L i).card = 4) (rSize : ∀ i, (R i).card = 4)
    (lLin : ∀ i j, i ≠ j → (L i ∩ L j).card = 1)
    (rLin : ∀ i j, i ≠ j → (R i ∩ R j).card = 1) :
    ∀ p, (cell L p).card = (cell R p).card := by
  have neEmpty (p : Pattern) (hp : p ≠ ∅) : (cell L p).card = (cell R p).card := by
    by_cases big : 2 ≤ p.card
    · rw [multi_cell_card L lLin p big,multi_cell_card R rLin p big,h]
    · have one : p.card = 1 := by
        have pc := card_pos.mpr (nonempty_iff_ne_empty.mpr hp)
        omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp one
      have l := single_cell_card L i lSize lLin
      have r := single_cell_card R i rSize rLin
      rw [h] at l
      omega
  intro p
  by_cases hp : p = ∅
  · subst p
    let nonemptyPatterns := (univ : Finset Pattern).erase ∅
    have total (D : Lines) :
        (∑ p ∈ nonemptyPatterns, (cell D p).card) + (cell D ∅).card = 15 := by
      have all := card_eq_sum_card_fiberwise (s := (univ : Finset Coord))
        (t := (univ : Finset Pattern)) (f := columnPattern D) (fun _ _ => mem_univ _)
      change (univ : Finset Coord).card = ∑ p, (cell D p).card at all
      rw [← sum_erase_add (s := univ) (f := fun p => (cell D p).card) (mem_univ ∅)] at all
      simpa [cell,nonemptyPatterns] using all.symm
    have l := total L
    have r := total R
    have eq : (∑ p ∈ nonemptyPatterns, (cell L p).card) =
        ∑ p ∈ nonemptyPatterns, (cell R p).card :=
      sum_congr rfl (fun p hp => neEmpty p (mem_erase.mp hp).1)
    rw [eq] at l
    omega
  · exact neEmpty p hp

theorem coordinate_relabel_of_cells {L R : Lines} (h : ∀ p, (cell L p).card = (cell R p).card) :
    ∃ τ : Equiv.Perm Coord, ∀ c, columnPattern R (τ c) = columnPattern L c := by
  classical
  let asCell (D : Lines) (p : Pattern) :
      {c : Coord // columnPattern D c = p} ≃ ↥(cell D p) :=
    Equiv.subtypeEquivRight (fun c => by simp [cell])
  let cells (p : Pattern) :
      {c : Coord // columnPattern L c = p} ≃ {c : Coord // columnPattern R c = p} :=
    (asCell L p).trans ((Fintype.equivOfCardEq (by simpa using h p)).trans (asCell R p).symm)
  let e := (Equiv.sigmaFiberEquiv (columnPattern L)).symm.trans
    ((Equiv.sigmaCongrRight cells).trans (Equiv.sigmaFiberEquiv (columnPattern R)))
  exact ⟨e,fun c => (cells (columnPattern L c) ⟨c,rfl⟩).property⟩

def permuteLines (σ : Equiv.Perm Line) (L : Lines) : Lines :=
  fun i => L (σ.symm i)

theorem permute_column (σ : Equiv.Perm Line) (L : Lines) (c : Coord) :
    columnPattern (permuteLines σ L) c = (Equiv.finsetCongr σ) (columnPattern L c) := by
  ext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  simp [permuteLines,Equiv.finsetCongr]

theorem permute_shared (σ : Equiv.Perm Line) (L : Lines) :
    shared (permuteLines σ L) = (shared L).map (Equiv.finsetCongr σ).toEmbedding := by
  let e := Equiv.finsetCongr σ
  have cols : columnPattern (permuteLines σ L) = e ∘ columnPattern L :=
    funext (permute_column σ L)
  have cardEq (q : Pattern) : (e q).card = q.card := card_map _
  simp only [shared,cols,Function.comp_apply,cardEq,map_eq_image,image_image]
  rfl

/-- Every five-line configuration is an actual coordinate relabeling of a
checkpoint representative, after permuting within the two marked classes. -/
theorem five_lines_normalize (L : Lines) (size : ∀ i, (L i).card = 4)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    ∃ σ ∈ markedPermutations, ∃ R ∈ representatives, ∃ τ : Equiv.Perm Coord,
      ∀ i, (L i).map τ.toEmbedding = decode R (σ i) := by
  obtain ⟨σ,hσ,R,hR,alignment⟩ := shared_normalizes L size linear
  have hshare := (permute_shared σ L).trans alignment
  have rvalid := representatives_valid R hR
  have agree := shared_cells_agree hshare (fun i => size (σ.symm i)) rvalid.1
    (fun i j h => linear (σ.symm i) (σ.symm j) (σ.symm.injective.ne h)) rvalid.2
  obtain ⟨τ,ht⟩ := coordinate_relabel_of_cells agree
  refine ⟨σ,hσ,R,hR,τ,fun i => ?_⟩
  ext d
  obtain ⟨c,rfl⟩ := τ.surjective d
  have h := congrArg (fun s : Pattern => σ i ∈ s) (ht c)
  simpa [permuteLines] using h.symm

#print axioms five_lines_normalize

end CoverForty.FiveOrbit
