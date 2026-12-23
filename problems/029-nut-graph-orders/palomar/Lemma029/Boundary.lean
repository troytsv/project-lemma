module

public import Lemma029.Balanced

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


namespace Boundary

open Nut19

theorem two : Good (clique (Fin 2)) 1 := by
  have h := cliqueGood (Fin 2) (by simp)
  norm_num at h
  exact h

abbrev W := V 4 (Fin 1) (Fin 2)
def G : SimpleGraph W := graph .meet 4 (diagGood (Fin 1)) two

def rel : Rel W := adj .meet Eq (clique _)

instance inst : DecidableRel rel := by
  rintro (⟨i,a⟩|⟨p,b⟩) (⟨j,c⟩|⟨q,d⟩) <;>
    simp only [rel,adj,times,Rule.link,clique,touch] <;> infer_instance

def z : W → ℤ
  | .inl _ => 0
  | .inr (p,b) =>
    (if p.val={0,1} then 1 else if p.val={2,3} then -1 else 0) * (if b=0 then 1 else -1)

theorem killed : ∀ v, (∑ w, if rel v w then z w else 0) = 0 := by decide +kernel

theorem bound : Fintype.card W = 16 ∧ balanced .meet (Fin 1) (Fin 2) 4 1 1 ∧
    distinct .meet (Fin 1) (Fin 2) 4 1 1 ∧ ¬IsNut G := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [W,V,Fintype.card_sum,Fintype.card_prod,cardPair,Fintype.card_fin];decide
  · norm_num [balanced,Rule.val]
  · norm_num [distinct,Rule.val]
  have t : InAdjKernel G (fun x => z x) := by
    intro v
    have h : (∑ w, if rel v w then (z w:ℝ) else 0) = 0 := by
      have e := congrArg (fun a : ℤ => (a:ℝ)) (killed v)
      push_cast at e
      exact e
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro w _
    by_cases e : G.Adj v w
    · rw [ite_eq_left e,ite_eq_left (show rel v w from e)]
    · rw [ite_eq_right e,ite_eq_right (show ¬rel v w from e)]
  rintro ⟨_,x,nz,span⟩
  obtain ⟨c,u⟩ := (span _).mp t
  have a := u (.inl (0,0))
  have e : c=0 := (mul_eq_zero.mp (show c*x (.inl (0,0)) = 0 by rw [← a];simp [z])).resolve_right (nz _)
  have b := u (.inr (edge 0 1 (by decide),0))
  simp [e,z,edge] at b

end Boundary

end NutInc
