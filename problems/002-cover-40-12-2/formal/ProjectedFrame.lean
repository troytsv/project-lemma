import IncidenceFrame

namespace CoverForty.Incidence
open Finset
noncomputable section

/-- Centered incidence kernel after projection away from the selected anchors. -/
def projectedKernel (B : Blocks) (k : ℕ) (x y : Point) : ℝ :=
  kernel B x y -
    k * (1 - (rank B x : ℝ)/3) * (1 - (rank B y : ℝ)/3) / (4 - (2:ℝ)*k/3)

private def dot (u v : Block → ℝ) : ℝ := ∑ i, u i * v i

private theorem dot_sub (u v w : Block → ℝ) :
    dot (fun i => u i - v i) w = dot u w - dot v w := by
  simp only [dot, sub_mul, sum_sub_distrib]

private theorem dot_scale (a : ℝ) (u v : Block → ℝ) :
    dot (fun i => a * u i) v = a * dot u v := by
  simp only [dot, mul_assoc, mul_sum]

private theorem dot_symm (u v : Block → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

private theorem dot_sum {I : Type*} [Fintype I] (u : I → Block → ℝ) (v : Block → ℝ) :
    dot (fun i => ∑ a, u a i) v = ∑ a, dot (u a) v := by
  simp only [dot, sum_mul]
  rw [sum_comm]

set_option maxHeartbeats 1000000 in
/-- The projected rank bound on any finite family of rows meeting each anchor once. -/
theorem weighted_projected_frame {X : Type*} [Fintype X] {B : Blocks} {k : ℕ}
    (hk : k ≤ 4) (anchor : Fin k → Point)
    (hr : ∀ a, rank B (anchor a) = 5)
    (hh : ∀ a b, a ≠ b → hits B (anchor a) (anchor b) = 1)
    (pts : X → Point) (hx : ∀ x a, hits B (pts x) (anchor a) = 1)
    (weights : X → ℝ) :
    (∑ x, weights x * projectedKernel B k (pts x) (pts x))^2 ≤
      (14 - (k:ℝ)) * ∑ x, ∑ y, weights x * weights y *
        (projectedKernel B k (pts x) (pts y))^2 := by
  classical
  let d : ℝ := 4 - (2:ℝ)*k/3
  have hkr : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  have hd : 0 < d := by dsimp [d]; linarith
  let U (a : Fin k) := centered B (anchor a)
  let h (i : Block) := ∑ a, U a i
  let c (x : X) : ℝ := 1 - (rank B (pts x) : ℝ)/3
  let V (x : X) (i : Block) := centered B (pts x) i - (c x/d)*h i
  have du (a b : Fin k) : dot (U a) (U b) = (if a=b then 4 else 0)-2/3 := by
    rw [show dot (U a) (U b) = kernel B (anchor a) (anchor b) from dot_eq B _ _]
    by_cases eq : a=b
    · subst b; rw [kernel_diag,hr]; norm_num
    · simp only [kernel,hr,hh a b eq,ite_eq_right eq]
      norm_num
  have dh (a : Fin k) : dot h (U a) = d := by
    simp only [h,dot_sum,du,sum_sub_distrib,sum_const]
    rw [sum_ite_eq' univ a (fun _ => (4:ℝ))]
    simp [d,nsmul_eq_mul]
    ring
  have dh' (a : Fin k) : dot (U a) h = d := (dot_symm (U a) h).trans (dh a)
  have dhh : dot h h = k*d := by
    rw [show dot h h = ∑ a, dot (U a) h from dot_sum U h]
    simp [dh',nsmul_eq_mul]
  have dx (x : X) (a : Fin k) : dot (centered B (pts x)) (U a) = c x := by
    rw [show dot (centered B (pts x)) (U a) = kernel B (pts x) (anchor a) from dot_eq B _ _]
    rw [kernel,hr,hx]
    push_cast
    dsimp [c]
    ring
  have dxh (x : X) : dot (centered B (pts x)) h = k*c x := by
    rw [dot_symm,show dot h (centered B (pts x)) =
      ∑ a, dot (U a) (centered B (pts x)) from dot_sum U _]
    simp [dot_symm (U _) (centered B (pts x)),dx,nsmul_eq_mul]
  have dvu (x : X) (a : Fin k) : dot (V x) (U a) = 0 := by
    simp only [V,dot_sub,dot_scale,dx,dh,div_mul_cancel₀ _ hd.ne']
    ring
  have dvh (x : X) : dot (V x) h = 0 := by
    simp only [V,dot_sub,dot_scale,dxh,dhh]
    field_simp [hd.ne']
    ring
  have dvv (x y : X) : dot (V x) (V y) = projectedKernel B k (pts x) (pts y) := by
    rw [show V x = (fun i => centered B (pts x) i - (c x/d)*h i) from rfl,
      dot_sub,dot_scale,dot_symm h (V y),dvh,dot_symm (centered B (pts x)) (V y),
      show V y = (fun i => centered B (pts y) i - (c y/d)*h i) from rfl,
      dot_sub,dot_scale,dot_symm h (centered B (pts x)),dxh,
      dot_symm (centered B (pts y)) (centered B (pts x)),
      show dot (centered B (pts x)) (centered B (pts y)) = kernel B (pts x) (pts y) from dot_eq B _ _]
    change kernel B (pts x) (pts y) - c y / d * (k*c x) - c x / d * 0 =
      kernel B (pts x) (pts y) - k*c x*c y/d
    ring
  let T : ℝ := ∑ x, weights x * projectedKernel B k (pts x) (pts x)
  let E : ℝ := ∑ x, ∑ y, weights x * weights y * (projectedKernel B k (pts x) (pts y))^2
  have dim : 0 < 14 - (k:ℝ) := by linarith
  let lam : ℝ := T/(14 - (k:ℝ))
  let a : ℝ := lam/4
  let b : ℝ := lam/(6*d)
  let W : (X ⊕ (Fin k ⊕ Unit)) → Block → ℝ := Sum.elim V (Sum.elim U fun _ => h)
  let w : (X ⊕ (Fin k ⊕ Unit)) → ℝ := Sum.elim weights (Sum.elim (fun _ => a) fun _ => b)
  have centerH : ∑ i, h i = 0 := by
    simp only [h]; rw [sum_comm]; simp [U,centered_sum]
  have centerW (x : X ⊕ (Fin k ⊕ Unit)) : ∑ i, W x i = 0 := by
    rcases x with x | (j | j)
    · change ∑ i, V x i = 0
      simp [V,sum_sub_distrib,← mul_sum,centered_sum,centerH]
    · exact centered_sum B (anchor j)
    · exact centerH
  have f := weighted_frame w W centerW
  have diagW (x : X ⊕ (Fin k ⊕ Unit)) :
      ∑ i, (W x i)^2 = dot (W x) (W x) := by simp only [dot,pow_two]
  simp only [diagW] at f
  change (∑ x, w x * dot (W x) (W x))^2 ≤
    14 * ∑ x, ∑ y, w x * w y * (dot (W x) (W y))^2 at f
  have duDiag (j : Fin k) : dot (U j) (U j) = 10/3 := by rw [du]; norm_num
  have duSquare (j : Fin k) : ∑ l, (dot (U j) (U l))^2 = (96+4*k)/9 := by
    have each (l : Fin k) : (dot (U j) (U l))^2 = (if l=j then 96/9 else 0) + 4/9 := by
      rw [du]
      by_cases eq : l=j
      · subst l; norm_num
      · simp [eq,Ne.symm eq]; norm_num
    simp_rw [each]
    rw [sum_add_distrib,sum_ite_eq' univ j (fun _ => (96:ℝ)/9)]
    simp [nsmul_eq_mul]
    ring
  have orthVU (x : X) (j : Fin k) : dot (U j) (V x) = 0 := (dot_symm _ _).trans (dvu x j)
  have orthVH (x : X) : dot h (V x) = 0 := (dot_symm _ _).trans (dvh x)
  simp only [Fintype.sum_sum_type,w,W,Sum.elim_inl,Sum.elim_inr,dvu,dvh,dvv,orthVU,orthVH,
    duDiag,dhh,dh,dh',sum_add_distrib,← mul_sum,duSquare,sum_const,
    card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul] at f
  have trace : (k:ℝ)*(a*(10/3)) + b*(k*d) = lam*k := by
    dsimp [a,b]
    field_simp [hd.ne']
    ring
  have energy : (k:ℝ)*(a*a*((96+4*k)/9) + a*b*d^2) +
      (k:ℝ)*(b*a*d^2) + b*b*(k*d)^2 = lam^2*k := by
    dsimp [a,b]
    field_simp [hd.ne']
    dsimp [d]
    ring
  have frame : (T + lam*k)^2 ≤ 14*(E + lam^2*k) := by
    convert f using 1
    · rw [← trace]
      dsimp [T]
      norm_num
      ring
    · rw [← energy]
      dsimp [E]
      simp
      ring
  have gap : (T+lam*k)^2 - 14*(E+lam^2*k) = 14*(T^2/(14-(k:ℝ))-E) := by
    dsimp [lam]
    field_simp [dim.ne']
    ring
  have div : T^2/(14-(k:ℝ)) ≤ E := by linarith only [frame,gap]
  simpa only [mul_comm E] using (div_le_iff₀ dim).mp div

#print axioms weighted_projected_frame
end
end CoverForty.Incidence
