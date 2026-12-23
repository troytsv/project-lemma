module

public import Lemma029.Bundle

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Bundle

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {R : Rel (I × A)} {S : Rel B} {r s : ℝ}

variable (C : Blocks R r) (H : Good S s) (t : ∀ b, ¬S b b)

theorem collapse (bal : balance A B r s)
    (f : W I A B → ℝ) (h : Nut19.InAdjKernel (graph C H t) f) :
    ∀ x y, f (.inl x) = f (.inl y) := by
  let g (x : I × A) := f (.inl x)
  have l (i : I) (a : A) : row R g (i,a) + ∑ b, f (.inr (i,b)) = 0 :=
    (left C H t f i a).symm.trans (h _)
  have z (i : I) (a b : A) : g (i,a) = g (i,b) :=
    fixed C g (fun j c d => add_right_cancel ((l j c).trans (l j d).symm)) i a b
  have y (i : I) (a : A) (b : B) : f (.inr (i,b)) = -(Fintype.card A:ℝ)*g (i,a)/s := by
    apply eqRow H.inj (f:=fun c => f (.inr (i,c))) (g:=fun _ => -(Fintype.card A:ℝ)*g (i,a)/s) _ b
    intro c
    rw [constRow H.reg,mul_div_cancel₀ _ H.pos.ne']
    have e : row S (fun u => f (.inr (i,u))) c + ∑ u, g (i,u) = 0 :=
      (right C H t f i c).symm.trans (h _)
    have w : (fun u => g (i,u)) = fun _ => g (i,a) := funext (fun u => z i u a)
    rw [w,sum_const,card_univ,nsmul_eq_mul] at e
    linarith
  have eigen (i : I) (a : A) : row R g (i,a) = r*g (i,a) := by
    have e := l i a
    have w : (fun b => f (.inr (i,b))) = fun _ => -(Fintype.card A:ℝ)*g (i,a)/s :=
      funext (y i a)
    rw [w,sum_const,card_univ,nsmul_eq_mul] at e
    have p := H.pos
    field_simp at e
    apply mul_left_cancel₀ p.ne'
    unfold balance at bal
    linear_combination e - g (i,a)*bal
  intro x y
  obtain ⟨⟨i,a⟩,_,top⟩ := univ.exists_max_image g (univ_nonempty_iff.mpr ⟨x⟩)
  have all (u : I × A) : g u = g (i,a) := by
    obtain ⟨j,b⟩ := u
    by_cases e : i=j
    · subst j; exact z i b a
    obtain ⟨c,hc⟩ := C.reach i a j e
    exact (z j b c).trans (Diag.tight C.good (fun u => top u (mem_univ _)) (eigen i a) hc)
  exact (all x).trans (all y).symm

theorem nut [Nonempty I] [Nonempty A] [Nonempty B] (bal : balance A B r s) :
    Nut19.IsNut (graph C H t) := by
  let z := profile I A B s (-(Fintype.card A:ℝ))
  have zero (w : W I A B) : row (graph C H t).Adj z w = 0 := by
    unfold z
    rcases w with ⟨i,a⟩|⟨i,b⟩
    · rw [rowL]; unfold balance at bal; linarith
    · rw [rowR]; ring
  refine ⟨inferInstance,z,?_,?_⟩
  · rintro (⟨i,a⟩|⟨i,b⟩)
    · exact H.pos.ne'
    · exact neg_ne_zero.mpr (by positivity : (Fintype.card A:ℝ) ≠ 0)
  intro f
  constructor
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty (I × A))
    have w := collapse C H t bal f h
    refine ⟨f (.inl x)/s,?_⟩
    rintro (⟨i,a⟩|⟨i,b⟩)
    · exact (w (i,a) x).trans (div_mul_cancel₀ _ H.pos.ne').symm
    apply eqRow H.inj (f:=fun c => f (.inr (i,c)))
      (g:=fun _ => f (.inl x)/s * -(Fintype.card A:ℝ)) _ b
    intro c
    rw [constRow H.reg,← mul_assoc,mul_div_cancel₀ _ H.pos.ne']
    have e := (right C H t f i c).symm.trans (h _)
    have u : (fun a => f (.inl (i,a))) = fun _ => f (.inl x) := funext (fun _ => w _ x)
    rw [u,sum_const,card_univ,nsmul_eq_mul] at e
    linarith
  · rintro ⟨c,h⟩ w
    change row (graph C H t).Adj f w = 0
    rw [funext h,factor,zero,mul_zero]
end Bundle

end NutInc
