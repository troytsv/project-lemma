import ManyAnchors
import CleanTriangle
import ProfileExclusion

namespace CoverForty.Incidence
open Finset

private theorem bonus_charge {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x : Point} (hx : x ∈ low B) :
    (∑ y ∈ (low B).erase x, bonus B x y) ≤ 5 + (if x ∈ duplicatedLow B then 3 else 0) := by
  classical
  let S := (low B).erase x
  let F := S.filter (fun y => row B x = row B y)
  have rx := (mem_filter.mp hx).2
  have bound := multiplicity_le_two cap cov x rx
  have sub : F ⊆ (univ.filter (fun y => row B y = row B x)).erase x := by
    intro y hy
    obtain ⟨ys,same⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp ys).1, mem_filter.mpr ⟨mem_univ _,same.symm⟩⟩
  have upper := card_le_card sub
  rw [card_erase_of_mem (by simp)] at upper
  have fc : F.card ≤ 1 := by omega
  have pointwise (y : Point) (hy : y ∈ S) : bonus B x y ≤ excess B x y +
      (if y ∈ F then 3 else 0) := by
    have ry := (mem_filter.mp (mem_of_mem_erase hy)).2
    have eq := hits_eq_iff_rows_eq rx ry
    have pos := positive_hits cov x y
    by_cases same : row B x = row B y
    · have e : excess B x y = 3 := by simp [excess,eq.mpr same]
      simp [F,hy,same,e,bonus]
    · have ne : excess B x y ≠ 3 := by
        intro e
        apply same
        apply eq.mp
        unfold excess at e
        omega
      simp [F,same,bonus,ne]
      split <;> omega
  have all := sum_le_sum pointwise
  have cut : S.filter (fun y => y ∈ F) = F := by
    ext y
    exact mem_filter.trans ⟨And.right,fun hy => ⟨(mem_filter.mp hy).1,hy⟩⟩
  have capE := sum_le_sum_of_subset (f := excess B x) (erase_subset_erase x (subset_univ (low B)))
  have budget := row_budget cap cov x
  change (∑ y ∈ S, excess B x y) ≤ _ at capE
  rw [sum_add_distrib,← sum_filter,cut,sum_const] at all
  simp only [nsmul_eq_mul,Nat.cast_id] at all
  change (∑ y ∈ S, bonus B x y) ≤ _
  by_cases dup : x ∈ duplicatedLow B
  · simp only [dup,ite_true]; omega
  · have emp : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ys,same⟩ := mem_filter.mp hy
      have ne := (mem_erase.mp ys).1.symm
      exact dup (mem_filter.mpr ⟨hx,ElevenCore.mem_doubledTypes.mpr
        ⟨rx,x,y,ne,rfl,same.symm⟩⟩)
    simp only [dup,ite_false,Nat.add_zero]
    rw [emp,card_empty] at all
    omega

theorem clean_marked_triangle {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (a : CleanAnchorData B) :
    ∃ x ∈ a.C, ∃ y ∈ a.C, ∃ z ∈ a.C, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      hits B x y = 1 ∧ hits B x z = 1 ∧ hits B y z = 1 := by
  classical
  by_contra none
  have cap (i : Block) := (full i).le
  obtain ⟨n,cs,zero⟩ := clean_triangle_boundary cap cov a.clean_sub a.size none
  let D := low B \ a.C
  let charge := fun x : Point => ∑ y ∈ (low B).erase x, bonus B x y
  have dc : D.card = 8 := by simp only [D,card_sdiff_of_subset a.clean_sub,n,cs]
  have parts := sum_sdiff a.clean_sub (f := charge)
  have zeroSum : ∑ x ∈ a.C, charge x = 0 := sum_eq_zero zero
  rw [zeroSum,Nat.add_zero] at parts
  have upper := sum_le_sum (s := D) (fun x hx => bonus_charge cap cov (mem_sdiff.mp hx).1)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,dc] at upper
  have countD := card_le_card (show D.filter (fun x => x ∈ duplicatedLow B) ⊆ duplicatedLow B from
    fun _ hy => (mem_filter.mp hy).2)
  rw [a.duplicated_card] at countD
  simp only [nsmul_eq_mul,Nat.cast_id] at upper
  change (∑ x ∈ D, charge x) ≤ _ at upper
  change (∑ x ∈ D, charge x) = totalBonus B at parts
  have lower := twenty_bonus_gt_52 full cov n
  omega

theorem two_marked_five {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (two : (ElevenCore.doubledTypes B).card = 2) :
    Nonempty (MarkedLowFamily B 5 2) := by
  obtain ⟨a⟩ := two_clean_anchors full cov two
  obtain ⟨x,hx,y,hy,z,hz,_,_,_,xy,xz,yz⟩ := clean_marked_triangle full cov a
  let p : Fin 5 → Point := ![a.p,a.q,x,y,z]
  have apq : hits B a.p a.q = 1 := by simpa [hits,a.p_row,a.q_row] using a.linear
  have pa (w : Point) (hw : w ∈ a.C) : hits B a.p w = 1 := by
    simpa [hits,a.p_row] using (a.unit_hits w hw).1
  have qa (w : Point) (hw : w ∈ a.C) : hits B a.q w = 1 := by
    simpa [hits,a.q_row] using (a.unit_hits w hw).2
  have symm (u v : Point) (h : hits B u v = 1) : hits B v u = 1 := by
    simpa [hits,inter_comm] using h
  have single (w : Point) (hw : w ∈ a.C) : row B w ∉ ElevenCore.doubledTypes B := by
    intro mem
    exact ((a.clean_iff w).mp hw).2.1 (mem_filter.mpr ⟨a.clean_sub hw,mem⟩)
  refine ⟨⟨p,?_,?_,?_⟩⟩
  · intro i
    fin_cases i <;> simp [p,rank,a.p_row,a.q_row,a.A_card,a.E_card] <;>
      first | exact (mem_filter.mp (a.clean_sub hx)).2 | exact (mem_filter.mp (a.clean_sub hy)).2 |
        exact (mem_filter.mp (a.clean_sub hz)).2
  · intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq,not_true_eq_false] <;>
      simp [p,apq,pa x hx,pa y hy,pa z hz,qa x hx,qa y hy,qa z hz,xy,xz,yz,
        symm _ _ apq,symm _ _ (pa x hx),symm _ _ (pa y hy),symm _ _ (pa z hz),
        symm _ _ (qa x hx),symm _ _ (qa y hy),symm _ _ (qa z hz),symm _ _ xy,
        symm _ _ xz,symm _ _ yz]
  · have first : row B a.p ∈ ElevenCore.doubledTypes B := by simp [a.doubled_exact,a.p_row]
    have second : row B a.q ∈ ElevenCore.doubledTypes B := by simp [a.doubled_exact,a.q_row]
    intro i
    fin_cases i <;> simp [p,first,second,single x hx,single y hy,single z hz]

/-- Every full hypothetical cover has a five-line core. The first two rows
have physical twins, and min(d,5) is the exact number of doubled rows marked. -/
theorem universal_five_mark {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) :
    Nonempty (MarkedLowFamily B 5 (min (ElevenCore.doubledTypes B).card 5)) := by
  have lower := at_least_two_doubles full cov
  by_cases two : (ElevenCore.doubledTypes B).card = 2
  · simpa [two] using two_marked_five full cov two
  · exact five_marked_low_rows full cov (by omega)

#print axioms universal_five_mark
#print axioms clean_marked_triangle
end CoverForty.Incidence
