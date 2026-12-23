module

public import Lemma029.Polar

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Binary
variable {A : Type} [AddCommGroup A] [Fintype A]
variable {Q : A → Bit} {r : ℝ}

abbrev Node (Q : A → Bit) := {x : A // Q x=0 ∧ x≠0}

def collinear (Q : A → Bit) : Rel (Node Q) :=
  fun x y => x≠y ∧ Q (x.val+y.val) = 0

def coeff (x y : Node Q) := weight (bil Q x.val y.val)

def transform (f : Node Q → ℝ) (x : Node Q) := ∑ y, coeff x y * f y


theorem restrict (h : Form Q r) (x : A) :
    (∑ y : Node Q, weight (bil Q x y.val)) =
      ((if x=0 then (Fintype.card A:ℝ) else 0) + r*weight (Q x))/2 - 1 := by
  let U := univ.filter (fun y : A => Q y=0 ∧ y≠0)
  rw [← sum_subtype U (by intro u; simp [U]) (fun y => weight (bil Q x y))]
  unfold U
  rw [sum_filter,← ortho h,← sumW h,← sum_add_distrib, div_eq_mul_inv,sum_mul]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq (0:A) (fun _ => (1:ℝ))]
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro y _
  by_cases hz : y=0
  · subst y
    rw [bzero h,h.base,wzero]; norm_num
  by_cases m : Q y=0
  · simp [m,hz,wzero,Ne.symm hz]; ring
  · by_cases b : bil Q x y=0 <;> norm_num [m,hz,weight,iw,Ne.symm hz,b]

theorem nodeSize (h : Form Q r) : (Fintype.card (Node Q):ℝ) =
    (Fintype.card A + r)/2 - 1 := by
  have z := restrict h 0
  simpa [bil,h.base,wzero,twoBit] using z

theorem coeffRows (h : Form Q r) (x : Node Q) :
    ∑ y, coeff x y = r/2-1 := by
  simpa [coeff,x.property.1,x.property.2,wzero] using restrict h x.val

theorem coeffDot (h : Form Q r) (x y : Node Q) :
    ∑ z, coeff x z * coeff z y =
      ((if x=y then (Fintype.card A:ℝ) else 0) + r*coeff x y)/2 - 1 := by
  trans ∑ z : Node Q, weight (bil Q (x.val+y.val) z.val)
  · apply sum_congr rfl; intro z _
    rw [coeff,coeff,bsymm Q z.val y.val,badd h,wmul]
  · rw [restrict h,cancelSelf h,Subtype.val_inj]
    simp [coeff,bil,x.property.1,y.property.1]

omit [Fintype A] in
theorem coeffDiag (x : Node Q) (h : x.val+x.val=0) (hz : Q 0=0) :
    coeff x x = 1 := by simp [coeff,bil,h,hz,x.property.1,wzero]

theorem entry (h : Form Q r) (f : Node Q → ℝ) (x : Node Q) :
    transform f x = 2*row (collinear Q) f x + 2*f x - ∑ y, f y := by
  rw [transform,row,mul_sum]
  conv_rhs => lhs; rhs; rw [← Fintype.sum_ite_eq x (fun y => 2*f y)]
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases e : x=y
  · subst y; simp [collinear,coeffDiag x (h.two _) h.base]; ring
  by_cases a : Q (x.val+y.val)=0 <;> simp [collinear,coeff,bil,x.property.1,y.property.1,
    weight,iw,e,a]; ring

theorem reg (h : Form Q r) : regular (collinear Q) (((Fintype.card A:ℝ) + 2*r - 8)/4) := by
  intro x
  have e := entry h (fun _ => 1) x
  simp only [transform,mul_one,coeffRows h,sum_const,card_univ,nsmul_eq_mul,nodeSize h] at e
  linarith

theorem square (h : Form Q r) (f : Node Q → ℝ) (x : Node Q) :
    transform (transform f) x =
      ((Fintype.card A:ℝ)*f x + r*transform f x)/2 - ∑ y, f y := by
  conv_lhs =>
    unfold transform
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,coeffDot h]
  rw [transform,mul_sum]
  conv_rhs => lhs; lhs; lhs; rw [← Fintype.sum_ite_eq x (fun y => (Fintype.card A:ℝ)*f y)]
  rw [← sum_add_distrib,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases e : x=y <;> simp [e] <;> ring

theorem faithful (h : Form Q r) (large : 8 < (Fintype.card A:ℝ) + 2*r) :
    NutInc.faithful (collinear Q) := by
  apply faithfulOfConst (reg h) (by linarith)
  intro f zero x y
  have e (i : Node Q) : transform f i = 2*f i - ∑ z, f z := by
    rw [entry h,zero,mul_zero,zero_add]
  have d (i : Node Q) :
      2*transform f i - (r/2-1)*(∑ z, f z) =
        ((Fintype.card A:ℝ)*f i + r*transform f i)/2 - ∑ z, f z := by
    rw [← square h]
    conv_rhs =>
      rw [transform]
      simp only [e,mul_sub,sum_sub_distrib,← sum_mul,coeffRows h]
    rw [transform,mul_sum]
    refine congrArg (· - _) (sum_congr rfl ?_)
    intro j _
    ring
  have eq (i : Node Q) := d i
  simp_rw [e] at eq
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show ((Fintype.card A:ℝ)+2*r-8) ≠ 0 by linarith)
  rw [mul_zero]
  linear_combination 2*(eq y) - 2*(eq x)

end Binary

end NutInc
