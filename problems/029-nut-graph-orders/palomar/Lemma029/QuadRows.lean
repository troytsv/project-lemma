module

public import Lemma029.QuadGraph

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {R : Rel X} {S : Rel Y} {r s : ℝ}

def extend (X Y : Type) (x : L → ℝ) (y : Q → ℝ) : V X Y → ℝ
  | .inl (i,_) => x i
  | .inr (p,_) => y p

theorem lineRow (F : Good R r) (H : Good S s) (f : V X Y → ℝ) (i : L) (a : X) :
    row (graph F H).Adj f (.inl (i,a)) =
      row (times (rel meet) R) (fun u => f (.inl u)) (i,a) +
      C (fun p => ∑ b : Y, f (.inr (p,b))) i := by
  rw [row,Fintype.sum_sum_type]
  refine congrArg (row (times (rel meet) R) (fun u => f (.inl u)) (i,a) + ·) ?_
  rw [Fintype.sum_prod_type]
  unfold C applyB
  apply sum_congr rfl; intro p _
  by_cases h : flag i p <;> simp [graph,adj,h]

theorem formRow (F : Good R r) (H : Good S s) (f : V X Y → ℝ) (p : Q) (b : Y) :
    row (graph F H).Adj f (.inr (p,b)) =
      row (times (rel close) S) (fun u => f (.inr u)) (p,b) +
      T (fun i => ∑ a : X, f (.inl (i,a))) p := by
  rw [row,Fintype.sum_sum_type,add_comm]
  refine congrArg (row (times (rel close) S) (fun u => f (.inr u)) (p,b) + ·) ?_
  rw [Fintype.sum_prod_type]
  unfold T applyB
  apply sum_congr rfl; intro i _
  by_cases h : flag i p <;> simp [graph,adj,h,flip]

theorem lineEq (F : Good R r) (H : Good S s) (x : L → ℝ) (y : Q → ℝ)
    (i : L) (a : X) :
    row (graph F H).Adj (extend X Y x y) (.inl (i,a)) =
      r*A x i + Fintype.card Y * C y i := by
  rw [lineRow,prodRow]
  simp only [extend,constRow F.reg,factor,asRow,sum_const,card_univ,nsmul_eq_mul]
  simp only [C,A,applyB,mul_sum,mul_ite,mul_zero]

theorem formEq (F : Good R r) (H : Good S s) (x : L → ℝ) (y : Q → ℝ)
    (p : Q) (b : Y) :
    row (graph F H).Adj (extend X Y x y) (.inr (p,b)) =
      s * B y p + Fintype.card X * T x p := by
  rw [formRow,prodRow]
  simp only [extend,constRow H.reg,factor,asRow,sum_const,card_univ,nsmul_eq_mul]
  simp only [T,B,applyB,mul_sum,mul_ite,mul_zero]

theorem flatten [Nonempty X] [Nonempty Y]
    (F : Good R r) (H : Good S s) (f : V X Y → ℝ)
    (h : Nut19.InAdjKernel (graph F H) f) :
    ∃ x y, f = extend X Y x y := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨b⟩ := ‹Nonempty Y›
  have z (v : V X Y) : row (graph F H).Adj f v = 0 := h v
  refine ⟨fun i => f (.inl (i,a)),fun p => f (.inr (p,b)),?_⟩
  funext u; rcases u with ⟨i,c⟩|⟨p,d⟩
  · apply flatLabels goodA F (fun j => f (.inl j)) _ a i c
    intro j u v
    have e := z (.inl (j,u)); have g := z (.inl (j,v))
    rw [lineRow] at e g
    exact add_right_cancel (e.trans g.symm)
  · apply flatLabels goodB H (fun j => f (.inr j)) _ b p d
    intro j u v
    have e := z (.inr (j,u)); have g := z (.inr (j,v))
    rw [formRow] at e g
    exact add_right_cancel (e.trans g.symm)


end Quad

end NutInc
