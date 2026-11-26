import IncidenceFrame

namespace CoverForty.Incidence
open Finset
noncomputable section

private def dot (u v : Block → ℝ) : ℝ := ∑ i, u i * v i

private theorem dot_add (u v w : Block → ℝ) :
    dot (fun i => u i + v i) w = dot u w + dot v w := by
  simp only [dot, add_mul, sum_add_distrib]

private theorem dot_scale (a : ℝ) (u v : Block → ℝ) :
    dot (fun i => a * u i) v = a * dot u v := by
  simp only [dot, mul_assoc, mul_sum]

private theorem dot_symm (u v : Block → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

private theorem dot_sum {I : Type*} [Fintype I] (u : I → Block → ℝ) (v : Block → ℝ) :
    dot (fun i => ∑ a, u a i) v = ∑ a, dot (u a) v := by
  simp only [dot, sum_mul]
  rw [sum_comm]

private theorem low_square_bound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) (q : totalBonus B ≤ 52) :
    ∑ x : ↥(low B), ∑ y : ↥(low B), ((hits B x y : ℝ) - 7/5)^2 ≤ 268 := by
  have lr (x : Point) (hx : x ∈ low B) : rank B x = 4 := (mem_filter.mp hx).2
  have row (x : Point) (hx : x ∈ low B) :
      ∑ y ∈ low B, ((hits B x y : ℝ)-7/5)^2 ≤
        54/5 + ∑ y ∈ (low B).erase x, (bonus B x y : ℝ) := by
    have each (y : Point) (hy : y ∈ (low B).erase x) :
        ((hits B x y : ℝ)-7/5)^2 =
          4/25 + (excess B x y : ℝ)/5 + bonus B x y := by
      have e : excess B x y + 1 = hits B x y :=
        Nat.sub_add_cancel (positive_hits cov x y)
      have le : hits B x y ≤ 4 := (card_le_card inter_subset_left).trans_eq (lr x hx)
      have range : excess B x y ≤ 3 := by omega
      rw [← e]
      interval_cases h : excess B x y <;> norm_num [bonus,h]
    have sub : (low B).erase x ⊆ univ.erase x := erase_subset_erase _ (subset_univ _)
    have es := sum_le_sum_of_subset (f := excess B x) sub
    have budget := row_budget cap cov x
    rw [lr x hx] at budget
    have e5 : ∑ y ∈ (low B).erase x, excess B x y ≤ 5 := by omega
    have e5r : (∑ y ∈ (low B).erase x, (excess B x y : ℝ)) ≤ 5 := by exact_mod_cast e5
    have hc : ((low B).erase x).card = 19 := by rw [card_erase_of_mem hx,n]
    rw [← sum_erase_add (s := low B) (f := fun y : Point => ((hits B x y : ℝ)-7/5)^2) hx,
      sum_congr rfl each]
    have diag : hits B x x = 4 := by simpa [hits,rank] using lr x hx
    simp only [diag,sum_add_distrib,div_eq_mul_inv,← sum_mul,sum_const,nsmul_eq_mul,hc]
    linarith
  rw [show (∑ x : ↥(low B), ∑ y : ↥(low B), ((hits B x y : ℝ)-7/5)^2) =
      ∑ x ∈ low B, ∑ y ∈ low B, ((hits B x y : ℝ)-7/5)^2 from
    calc
      _ = ∑ x : ↥(low B), ∑ y ∈ low B, ((hits B x y : ℝ)-7/5)^2 :=
        sum_congr rfl fun x _ => sum_coe_sort (low B) (fun y => ((hits B x y : ℝ)-7/5)^2)
      _ = _ := sum_coe_sort (low B) (fun x => ∑ y ∈ low B, ((hits B x y : ℝ)-7/5)^2)]
  have h := sum_le_sum row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,n,← Nat.cast_sum] at h
  rw [← totalBonus] at h
  have qr : (totalBonus B : ℝ) ≤ 52 := by exact_mod_cast q
  linarith

set_option maxHeartbeats 800000 in
/-- Four rank-five rows with unit intersections force the low rows into a
centered subspace of dimension at most ten. -/
theorem four_high_frame {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) (q : totalBonus B ≤ 52)
    (high : Fin 4 → Point) (hr : ∀ a, rank B (high a) = 5)
    (hh : ∀ a b, a ≠ b → hits B (high a) (high b) = 1)
    (lh : ∀ x ∈ low B, ∀ a, hits B x (high a) = 1) : False := by
  classical
  let U (a : Fin 4) := centered B (high a)
  let h (i : Block) := ∑ a, U a i
  let V (x : ↥(low B)) (i : Block) := centered B x i + (1/4)*h i
  have lr (x : ↥(low B)) : rank B x = 4 := (mem_filter.mp x.2).2
  have du (a b : Fin 4) : dot (U a) (U b) = (if a=b then 4 else 0)-2/3 := by
    rw [show dot (U a) (U b) = kernel B (high a) (high b) from dot_eq B _ _]
    by_cases eq : a=b
    · subst b; rw [kernel_diag,hr]; norm_num
    · simp only [kernel,hr,hh a b eq,ite_eq_right eq]
      norm_num
  have dh (a : Fin 4) : dot h (U a) = 4/3 := by
    simp only [h,dot_sum,du,sum_sub_distrib,sum_const]
    rw [sum_ite_eq' univ a (fun _ => (4:ℝ))]
    norm_num
  have dh' (a : Fin 4) : dot (U a) h = 4/3 := (dot_symm (U a) h).trans (dh a)
  have dhh : dot h h = 16/3 := by
    calc
      dot h h = ∑ a, dot (U a) h := dot_sum U h
      _ = _ := by simp_rw [dot_symm (U _) h,dh]; norm_num
  have dx (x : ↥(low B)) (a : Fin 4) : dot (centered B x) (U a) = -1/3 := by
    rw [show dot (centered B x) (U a) = kernel B x (high a) from dot_eq B _ _]
    rw [kernel,lr,hr,lh x x.2]
    norm_num
  have dxh (x : ↥(low B)) : dot (centered B x) h = -4/3 := by
    rw [dot_symm]
    rw [show dot h (centered B x) = ∑ a, dot (U a) (centered B x) from dot_sum U _]
    simp_rw [dot_symm (U _) (centered B x),dx]
    norm_num
  have dvu (x : ↥(low B)) (a : Fin 4) : dot (V x) (U a) = 0 := by
    simp only [V,dot_add,dot_scale,dx,dh]; norm_num
  have dvh (x : ↥(low B)) : dot (V x) h = 0 := by
    simp only [V,dot_add,dot_scale,dxh,dhh]; norm_num
  have dvv (x y : ↥(low B)) : dot (V x) (V y) = hits B x y - 7/5 := by
    rw [show V x = (fun i => centered B x i + (1/4)*h i) from rfl,dot_add,dot_scale,
      dot_symm h (V y),dvh,dot_symm (centered B x) (V y),
      show V y = (fun i => centered B y i + (1/4)*h i) from rfl,dot_add,dot_scale,
      dot_symm h (centered B x),dxh,dot_symm (centered B y) (centered B x),
      show dot (centered B x) (centered B y) = kernel B x y from dot_eq B _ _,
      kernel,lr,lr]
    norm_num
    ring
  have dvdiag (x : ↥(low B)) : dot (V x) (V x) = 13/5 := by
    have diag : hits B x x = 4 := by simpa [hits,rank] using lr x
    rw [dvv,diag]; norm_num
  let W : (↥(low B) ⊕ (Fin 4 ⊕ Unit)) → Block → ℝ :=
    Sum.elim V (Sum.elim U fun _ => h)
  let w : (↥(low B) ⊕ (Fin 4 ⊕ Unit)) → ℝ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 13/10) fun _ => 13/20)
  have centerH : ∑ i, h i = 0 := by
    simp only [h]; rw [sum_comm]; simp [U,centered_sum]
  have centerV (x : ↥(low B)) : ∑ i, V x i = 0 := by
    simp [V,sum_add_distrib,← mul_sum,centered_sum,centerH]
  have centerW (x : ↥(low B) ⊕ (Fin 4 ⊕ Unit)) : ∑ i, W x i = 0 := by
    rcases x with x | (a | u)
    · exact centerV x
    · exact centered_sum B (high a)
    · exact centerH
  have f := weighted_frame w W centerW
  have diagW (x : ↥(low B) ⊕ (Fin 4 ⊕ Unit)) :
      ∑ i, (W x i)^2 = dot (W x) (W x) := by simp only [dot,pow_two]
  simp only [diagW] at f
  change (∑ x, w x * dot (W x) (W x))^2 ≤
    14 * ∑ x, ∑ y, w x * w y * (dot (W x) (W y))^2 at f
  have duDiag (a : Fin 4) : dot (U a) (U a) = 10/3 := by rw [du]; norm_num
  have duSquare (a : Fin 4) : ∑ b, (dot (U a) (U b))^2 = 112/9 := by
    have each (b : Fin 4) : (dot (U a) (U b))^2 = (if b=a then 100/9 else 4/9) := by
      rw [du]
      by_cases eq : b=a
      · subst b; norm_num
      · simp [eq,Ne.symm eq]; norm_num
    simp_rw [each]
    rw [← sum_erase_add (s := univ) (f := fun b : Fin 4 =>
      if b=a then (100:ℝ)/9 else 4/9) (mem_univ a)]
    rw [sum_congr rfl (g := fun _ => (4:ℝ)/9) (fun b hb => ite_eq_right (mem_erase.mp hb).1)]
    norm_num
  have hLow := low_square_bound cap cov n q
  simp only [Fintype.sum_sum_type,w,W,Sum.elim_inl,Sum.elim_inr,one_mul,mul_one,
    dvu,dvh,dvdiag,duDiag,dhh,dh,dh',dot_symm h, dot_symm (U _) (V _),
    sum_add_distrib,← mul_sum,duSquare,dvv,sum_const,Fintype.card_coe,
    card_univ,Fintype.card_fin,Fintype.card_unit,n,nsmul_eq_mul] at f
  norm_num at f
  change (132496:ℝ)/25 ≤ 14 *
    ((∑ x : ↥(low B), ∑ y : ↥(low B), ((hits B x y : ℝ)-7/5)^2) + 2704/25) at f
  linarith only [f,hLow]

#print axioms four_high_frame
end
end CoverForty.Incidence
