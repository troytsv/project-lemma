import Point22

open Finset
namespace Stars15.Grid

abbrev Matrix43 := Fin 4 → Fin 3 → ℝ
noncomputable def value (M : Matrix43) : Index → ℝ :=
  Sum.elim (fun _ => 5) (fun c => M c.1 c.2)
noncomputable def weight (M : Matrix43) : Edge → ℝ :=
  Function.extend code (value M) (fun _ => 0)
noncomputable def support (M : Matrix43) : Family :=
  (univ.filter fun i : Index => 0 < value M i).image code

theorem weight_code (M : Matrix43) (i : Index) : weight M (code i) = value M i :=
  Function.Injective.extend_apply (fun j k => distinct j k) _ _ i

theorem mem_support (M : Matrix43) (e : Edge) :
    e ∈ support M ↔ (∃ p, e = point p) ∨ (∃ c, 0 < M c.1 c.2 ∧ e = cell c) := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    cases i with
    | inl p => exact Or.inl ⟨p,rfl⟩
    | inr c => exact Or.inr ⟨c,(mem_filter.mp hi).2,rfl⟩
  · rintro (⟨p,rfl⟩ | ⟨c,h,rfl⟩)
    · exact mem_image.mpr ⟨Sum.inl p,mem_filter.mpr ⟨mem_univ _,show (0:ℝ) < 5 by norm_num⟩,rfl⟩
    · exact mem_image.mpr ⟨Sum.inr c,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

variable (M : Matrix43) (nn : ∀ r j, 0 ≤ M r j)
    (rows : ∀ r, ∑ j, M r j = 9) (cols : ∀ j, ∑ r, M r j = 12)

include nn in
theorem value_nn (i : Index) : 0 ≤ value M i := by
  cases i with
  | inl p => exact show (0:ℝ) ≤ 5 by norm_num
  | inr c => exact nn c.1 c.2

include nn in
theorem absent (e : Edge) (h : e ∉ support M) : weight M e = 0 := by
  by_cases exists_code : ∃ i, code i = e
  · obtain ⟨i,rfl⟩ := exists_code
    rw [weight_code]
    exact le_antisymm (le_of_not_gt (fun pos =>
      h (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pos⟩,rfl⟩))) (value_nn M nn i)
  · exact Function.extend_apply' _ _ _ exists_code

include nn in
/-- Transfer a sum to the distinct geometric indices, adding back only zero terms. -/
theorem sum_by_index (g : Edge → ℝ) :
    (∑ e ∈ support M, g e * weight M e) =
    (∑ p : Point, g (point p) * 5) + (∑ c : Cell, g (cell c) * M c.1 c.2) := by
  unfold support
  rw [sum_image (fun i _ j _ => distinct i j)]
  simp only [weight_code]
  rw [sum_filter_of_ne, Fintype.sum_sum_type]
  · rfl
  · intro i _ ne
    exact lt_of_le_of_ne (value_nn M nn i) (right_ne_zero_of_mul ne).symm

include nn rows in
theorem total : (∑ e ∈ support M, weight M e) = 81 := by
  have h := sum_by_index M nn (fun _ => 1)
  simp only [one_mul] at h
  rw [h,Fintype.sum_prod_type (fun c : Cell => M c.1 c.2)]
  norm_num [rows,Point,Fintype.card_prod]

include nn rows cols in
theorem full (x : Site) : (∑ e ∈ support M with x ∈ e, weight M e) = 24 := by
  have h := sum_by_index M nn (fun e => if x ∈ e then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  rw [sum_filter,h]
  rcases labels x with ⟨r,j,rfl⟩ | ⟨j,rfl⟩
  · have a : (∑ p : Point, if line r j ∈ point p then (5:ℝ) else 0) = 15 := by
      rw [← sum_filter,sum_const,line_points]
      norm_num
    rw [a,Fintype.sum_prod_type]
    simp only [line_cell,sum_ite_irrel,sum_const_zero,rows]
    simp
    norm_num
  · simp only [extra_points,ite_false,sum_const_zero,zero_add]
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [extra_cell,sum_ite_irrel,sum_const_zero,cols]
    fin_cases j <;> norm_num [Fin.sum_univ_succ]

include nn rows cols in
/-- Every transportation array gives an actual intersecting weighted family.
The discarded cells have weight zero, as do all unlisted subsets. -/
theorem converse :
    ∃ (S : Family) (W : Edge → ℝ),
      (∀ e, e ∈ S ↔ (∃ p, e = point p) ∨ (∃ c, 0 < M c.1 c.2 ∧ e = cell c)) ∧
      (∀ p, W (point p) = 5) ∧ (∀ c, W (cell c) = M c.1 c.2) ∧
      (∀ e ∉ S, W e = 0) ∧ (∀ e ∈ S, 0 < W e) ∧
      (∀ e ∈ S, ∀ f ∈ S, (e ∩ f).Nonempty) ∧
      (∑ e ∈ S, W e) = 81 ∧ (∀ x, (∑ e ∈ S with x ∈ e, W e) = 24) := by
  refine ⟨support M,weight M,mem_support M,fun p => weight_code M (.inl p),
    fun c => weight_code M (.inr c),absent M nn,?_,?_,total M nn rows,full M nn rows cols⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [weight_code]
    exact (mem_filter.mp hi).2
  · intro e he f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact meet i j

#print axioms converse
end Stars15.Grid
