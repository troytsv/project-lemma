module

public import Lemma029.Graph

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable (rule : Rule)
variable {R : Rel A} {S : Rel B} {r s : ℝ}

def extend (A B : Type) (x : Fin n → ℝ) (y : Pair n → ℝ) : V n A B → ℝ
  | .inl (i,_) => x i
  | .inr (p,_) => y p

theorem pointRow (F : Good R r) (H : Good S s) (f : V n A B → ℝ) (i : Fin n) (a : A) :
    row (graph rule n F H).Adj f (.inl (i,a)) =
      row (times (clique (Fin n)) R) (fun u => f (.inl u)) (i,a) +
      starSum (fun p => ∑ b : B, f (.inr (p,b))) i := by
  rw [row,Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type,starSum]
  apply sum_congr rfl; intro p _
  by_cases h : i ∈ p.val <;> simp [graph,adj,h]

theorem pairRow (F : Good R r) (H : Good S s) (f : V n A B → ℝ) (p : Pair n) (b : B) :
    row (graph rule n F H).Adj f (.inr (p,b)) =
      row (times rule.link S) (fun u => f (.inr u)) (p,b) +
      ends (fun i => ∑ a : A, f (.inl (i,a))) p := by
  rw [row,Fintype.sum_sum_type,add_comm]
  congr 1
  rw [Fintype.sum_prod_type,ends]
  apply sum_congr rfl; intro i _
  by_cases h : i ∈ p.val <;> simp [graph,adj,h]

theorem factor {U : Type} [Fintype U] (D : Rel U) (f : U → ℝ) (c : ℝ) (i : U) :
    row D (fun j => c * f j) i = c * row D f i := by
  simp only [row,mul_sum,mul_ite,mul_zero]

theorem pointEq (F : Good R r) (H : Good S s) (x : Fin n → ℝ) (y : Pair n → ℝ)
    (i : Fin n) (a : A) :
    row (graph rule n F H).Adj (extend A B x y) (.inl (i,a)) =
      r*((∑ j, x j)-x i) + Fintype.card B * starSum y i := by
  rw [pointRow rule,prodRow]
  simp only [extend,constRow F.reg,factor,cliqueRow,sum_const,card_univ,nsmul_eq_mul]
  simp only [starSum,mul_sum,mul_ite,mul_zero]

theorem pairEq (F : Good R r) (H : Good S s) (x : Fin n → ℝ) (y : Pair n → ℝ)
    (p : Pair n) (b : B) :
    row (graph rule n F H).Adj (extend A B x y) (.inr (p,b)) =
      s * row rule.link y p + Fintype.card A * ends x p := by
  rw [pairRow rule,prodRow]
  simp only [extend,constRow H.reg,factor,sum_const,card_univ,nsmul_eq_mul]
  simp only [ends,mul_sum,mul_ite,mul_zero]

theorem flatLabels (F : Good R r) (H : Good S s) (f : A × B → ℝ)
    (h : ∀ i a b, row (times R S) f (i,a) = row (times R S) f (i,b))
    (a : B) : ∀ i b, f (i,b) = f (i,a) := by
  have c (i : A) (b : B) : row S (fun j => f (i,j)) b = row S (fun j => f (i,j)) a := by
    apply eqRow F.inj (f:=fun i => row S (fun j => f (i,j)) b)
      (g:=fun i => row S (fun j => f (i,j)) a) _ i
    intro k; rw [← prodRow,← prodRow,h k b a]
  intro i b
  have eq (j : B) : row S (fun k => f (i,k)) j =
      row S (fun _ => row S (fun l => f (i,l)) a / s) j := by
    rw [constRow H.reg,c i j,mul_div_cancel₀ _ H.pos.ne']
  exact (eqRow H.inj eq b).trans (eqRow H.inj eq a).symm

theorem flatten [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (f : V n A B → ℝ)
    (h : Nut19.InAdjKernel (graph rule n F H) f) :
    ∃ x y, f = extend A B x y := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have z (v : V n A B) : row (graph rule n F H).Adj f v = 0 := h v
  refine ⟨fun i => f (.inl (i,a)),fun p => f (.inr (p,b)),?_⟩
  funext u; rcases u with ⟨i,c⟩|⟨p,d⟩
  · have hK := cliqueGood (Fin n) (by rw [Fintype.card_fin]; omega)
    apply flatLabels hK F (fun j => f (.inl j)) _ a i c
    intro j u v
    have e := z (.inl (j,u)); have g := z (.inl (j,v))
    rw [pointRow rule] at e g
    exact add_right_cancel (e.trans g.symm)
  · apply flatLabels (rule.good hn) H (fun j => f (.inr j)) _ b p d
    intro j u v
    have e := z (.inr (j,u)); have g := z (.inr (j,v))
    rw [pairRow rule] at e g
    exact add_right_cancel (e.trans g.symm)

end NutInc
