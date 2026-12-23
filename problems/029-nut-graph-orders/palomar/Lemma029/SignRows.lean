module

public import Lemma029.Binary

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Binary

variable {A : Type} [AddCommGroup A] [Fintype A]
variable {Q : A → Bit} {r : ℝ}

def linked (Q : A → Bit) : Rel A := fun i j => Q (i+j) ≠ 0

theorem weightEq (x : Bit) : weight x = 1 - 2 * (if x≠0 then (1:ℝ) else 0) := by
  by_cases h : x=0 <;> norm_num [h,weight,iw]

theorem massAt (h : Form Q r) (i : A) : ∑ x, weight (Q (x+i)) = r :=
  (Equiv.sum_comp (Equiv.addRight i) (fun x => weight (Q x))).trans h.mass

theorem signSum (i : A) (f : A → ℝ) :
    ∑ x, weight (Q (x+i)) * f x = (∑ x, f x) - 2 * row (linked Q) f i := by
  rw [row,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [weightEq,add_comm j i]
  by_cases e : Q (i+j) = 0 <;> simp [linked,e]; ring

theorem linkReg (h : Form Q r) : regular (linked Q) (((Fintype.card A:ℝ) - r)/2) := by
  intro i
  have e := signSum (Q:=Q) i (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,massAt h] at e
  linarith

theorem linkInj (h : Form Q r) (hr : r<0) : faithful (linked Q) := by
  intro f z i
  have constantRow (j : A) : ∑ x, weight (Q (x+j)) * f x = ∑ x, f x := by
    rw [signSum,z j,mul_zero,sub_zero]
  have mass : (∑ x, f x) = 0 := by
    have e : (Fintype.card A:ℝ) * ∑ x, f x = r * ∑ x, f x := by
      calc
        _ = ∑ j : A, ∑ x, weight (Q (x+j)) * f x := by
          simp only [constantRow,sum_const,card_univ,nsmul_eq_mul]
        _ = _ := by
          rw [sum_comm,mul_sum]
          apply sum_congr rfl
          intro x _
          rw [← sum_mul]
          simp_rw [add_comm x,massAt h]
    exact (mul_eq_zero.mp (show ((Fintype.card A:ℝ)-r)*(∑ x, f x) = 0 by
      rw [sub_mul,e,sub_self])).resolve_left (by
        have : (0:ℝ) ≤ Fintype.card A := by positivity
        linarith)
  have prod : (Fintype.card A:ℝ) * f i = 0 := by
    calc
      _ = ∑ x, (∑ j, weight (Q (j+x)) * weight (Q (j+i))) * f x := by
        simp only [h.dot,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      _ = _ := by
        simp_rw [sum_mul]
        rw [sum_comm]
        apply sum_eq_zero
        intro j _
        simp_rw [mul_right_comm (weight _) (weight (Q (j+i))) (f _), ← sum_mul]
        simp_rw [add_comm j,constantRow,mass,zero_mul]
  exact (mul_eq_zero.mp prod).resolve_left (by positivity)

theorem bridge (h : Form Q r) (hr : r<0) {x y : A} (hx : Q x ≠ 0) (hy : Q y ≠ 0) :
    ∃ w, Q w ≠ 0 ∧ Q (w+x) ≠ 0 ∧ Q (w+y) ≠ 0 := by
  by_contra! hn
  have t (u : A) (hu : Q u ≠ 0) :
      (∑ w, (1-weight (Q w))*weight (Q (w+u))) = r := by
    have e : (0:A) ≠ u := by rintro rfl; exact hu h.base
    simp only [sub_mul,one_mul,sum_sub_distrib,massAt h]
    have z := h.dot 0 u
    simpa [e] using z
  have ge : 0 ≤ ∑ w, (1-weight (Q w)) * (weight (Q (w+x)) + weight (Q (w+y))) := by
    apply sum_nonneg
    intro w _
    by_cases a : Q w=0
    · simp [weight,iw,a]
    by_cases b : Q (w+x)=0
    · by_cases c : Q (w+y)=0 <;> norm_num [weight,iw,a,b,c]
    · norm_num [weight,iw,a,b,hn w a b]
  simp only [mul_add,sum_add_distrib,t x hx,t y hy] at ge
  linarith

end Binary

end NutInc
