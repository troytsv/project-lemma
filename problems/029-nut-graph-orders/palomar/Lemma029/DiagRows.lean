module

public import Lemma029.Diagonal

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

variable (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S)

def lift (A B : Type) (x y : ZMod n → ℝ) : W n A B → ℝ
  | .inl (i,_) => x i
  | .inr (i,_) => y i

theorem left (f : W n A B → ℝ) (i : ZMod n) (a : A) :
    row (graph C F H t).Adj f (.inl (i,a)) =
    row (times D R) (fun x => f (.inl x)) (i,a) + ∑ b, f (.inr (i,b)) := by
  rw [row,Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  trans ∑ j, if i=j then ∑ b, f (.inr (j,b)) else 0
  · apply sum_congr rfl
    intro j _; by_cases h : i=j <;> simp [graph,adj,h]
  · simp

theorem right (f : W n A B → ℝ) (i : ZMod n) (b : B) :
    row (graph C F H t).Adj f (.inr (i,b)) =
    row (times E S) (fun y => f (.inr y)) (i,b) + ∑ a, f (.inl (i,a)) := by
  rw [row,Fintype.sum_sum_type,add_comm]
  congr 1
  rw [Fintype.sum_prod_type]
  trans ∑ j, if j=i then ∑ a, f (.inl (j,a)) else 0
  · apply sum_congr rfl
    intro j _; by_cases h : j=i <;> simp [graph,adj,h]
  · simp

theorem lrow (x y : ZMod n → ℝ) (i : ZMod n) (a : A) :
    row (graph C F H t).Adj (lift A B x y) (.inl (i,a)) =
    r * row D x i + Fintype.card B * y i := by
  rw [left,prodRow]
  simp only [lift,constRow F.reg,factor,sum_const,card_univ,nsmul_eq_mul]

theorem rrow (x y : ZMod n → ℝ) (i : ZMod n) (b : B) :
    row (graph C F H t).Adj (lift A B x y) (.inr (i,b)) =
    s * row E y i + Fintype.card A * x i := by
  rw [right,prodRow]
  simp only [lift,constRow H.reg,factor,sum_const,card_univ,nsmul_eq_mul]

theorem reduce (a : A) (b : B) (f : W n A B → ℝ)
    (h : Nut19.InAdjKernel (graph C F H t) f) : ∃ x y, f = lift A B x y := by
  have z (w : W n A B) : row (graph C F H t).Adj f w = 0 := h w
  refine ⟨fun i => f (.inl (i,a)),fun j => f (.inr (j,b)),?_⟩
  funext v
  rcases v with ⟨i,j⟩|⟨i,j⟩
  · apply flatLabels C.first F (fun p => f (.inl p)) _ a i j
    intro l u v
    have x := z (.inl (l,u))
    have y := z (.inl (l,v))
    rw [left] at x y
    exact add_right_cancel (x.trans y.symm)
  · apply flatLabels C.second H (fun p => f (.inr p)) _ b i j
    intro l u v
    have x := z (.inr (l,u))
    have y := z (.inr (l,v))
    rw [right] at x y
    exact add_right_cancel (x.trans y.symm)

def balanced (A B : Type) [Fintype A] [Fintype B] (d e r s : ℝ) : Prop :=
  d*e*r*s = Fintype.card A * (Fintype.card B : ℝ)

include C F H in
theorem paired (o : Odd n) (bal : balanced A B d e r s)
    (x y : ZMod n → ℝ)
    (l : ∀ i, r*row D x i + Fintype.card B*y i = 0)
    (r' : ∀ i, s*row E y i + Fintype.card A*x i = 0) :
    ∀ i j, x i = x j := by
  apply uniform o C
  intro i
  have rel : (fun j => r*row D x j) = fun j => (-(Fintype.card B:ℝ))*y j := by
    funext j; linarith [l j]
  have g := congrArg (fun v => row E v i) rel
  simp only [factor] at g
  apply mul_left_cancel₀ (mul_pos F.pos H.pos).ne'
  unfold balanced at bal
  linear_combination s*g - x i*bal - (Fintype.card B:ℝ)*r' i

theorem nut [Nonempty A] [Nonempty B] (o : Odd n) (bal : balanced A B d e r s) :
    Nut19.IsNut (graph C F H t) := by
  let z := lift (n:=n) A B (fun _ => -(Fintype.card B:ℝ)) (fun _ => d*r)
  have b0 : (Fintype.card B:ℝ) ≠ 0 := by positivity
  have pos := mul_pos C.first.pos F.pos
  have zero (w : W n A B) : row (graph C F H t).Adj z w = 0 := by
    unfold z
    rcases w with ⟨i,a⟩|⟨i,b⟩
    · rw [lrow,constRow C.first.reg]; ring
    · rw [rrow,constRow C.second.reg]; unfold balanced at bal; linarith
  refine ⟨inferInstance,z,?_,?_⟩
  · rintro (⟨i,a⟩|⟨i,b⟩)
    · exact neg_ne_zero.mpr b0
    · exact pos.ne'
  intro f
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨x,y,rfl⟩ := reduce C F H t a b f h
    have l (i : ZMod n) := (lrow C F H t x y i a).symm.trans (h (.inl (i,a)))
    have g (i : ZMod n) := (rrow C F H t x y i b).symm.trans (h (.inr (i,b)))
    have flat : x = fun _ => x 0 := funext (fun i => paired C F H o bal x y l g i 0)
    refine ⟨-(x 0)/(Fintype.card B:ℝ),?_⟩
    rintro (⟨i,j⟩|⟨i,j⟩)
    · change x i = -(x 0)/(Fintype.card B:ℝ) * -(Fintype.card B:ℝ)
      rw [congrFun flat i,mul_neg,div_mul_cancel₀ _ b0,neg_neg]
    · change y i = -(x 0)/(Fintype.card B:ℝ)*(d*r)
      have e := l i
      rw [flat,constRow C.first.reg] at e
      rw [div_mul_eq_mul_div,eq_div_iff b0]
      linarith
  · rintro ⟨c,h⟩ w
    change row (graph C F H t).Adj f w = 0
    rw [funext h,factor,zero,mul_zero]

end Diag

end NutInc
