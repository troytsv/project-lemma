module

public import Lemma029.DiagApply

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Bundle

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable {R : Rel (I × A)} {S : Rel B} {r s : ℝ}

def lifts (f : Equiv.Perm (I × A)) (p : Equiv.Perm I) :=
  ∀ z, (f z).1 = p z.1

structure Blocks (R : Rel (I × A)) (r : ℝ) : Prop where
  good : Good R r
  loop : ∀ x, ¬ R x x
  across : ∀ {x y u v}, R x y → R u v →
    ∃ f p, preserves R f ∧ lifts f p ∧ f x = u ∧ f y = v
  inside : ∀ i a b, ∃ f, preserves R f ∧ lifts f (Equiv.refl _) ∧ f (i,a) = (i,b)
  reach : ∀ i a j, i ≠ j → ∃ b, R (i,a) (j,b)

abbrev W (I A B : Type) := (I × A) ⊕ (I × B)

def adj (R : Rel (I × A)) (S : Rel B) : Rel (W I A B)
  | .inl x,.inl y => R x y
  | .inr (i,b),.inr (j,c) => i=j ∧ S b c
  | .inl (i,_),.inr (j,_) | .inr (j,_),.inl (i,_) => i=j

variable (C : Blocks R r) (H : Good S s) (t : ∀ b, ¬S b b)

def graph : SimpleGraph (W I A B) where
  Adj := adj R S
  symm := by
    constructor
    rintro (⟨i,a⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,g⟩) h
    · exact C.good.sym h
    · exact h
    · exact h
    · exact ⟨Eq.symm h.1,H.sym h.2⟩
  loopless := by
    constructor
    rintro (⟨i,a⟩|⟨i,b⟩) h
    · exact C.loop (i,a) h
    · exact t b h.2

theorem left (f : W I A B → ℝ) (i : I) (a : A) :
    row (graph C H t).Adj f (.inl (i,a)) =
    row R (fun x => f (.inl x)) (i,a) + ∑ b, f (.inr (i,b)) := by
  rw [row,Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  trans ∑ j, if i=j then ∑ b, f (.inr (j,b)) else 0
  · apply sum_congr rfl
    intro j _; by_cases h : i=j <;> simp [graph,adj,h]
  · simp

theorem right (f : W I A B → ℝ) (i : I) (b : B) :
    row (graph C H t).Adj f (.inr (i,b)) =
    row S (fun c => f (.inr (i,c))) b + ∑ a, f (.inl (i,a)) := by
  rw [row,Fintype.sum_sum_type,add_comm]
  have r₀ : (∑ y : I × B, if (graph C H t).Adj (.inr (i,b)) (.inr y)
      then f (.inr y) else 0) = row S (fun c => f (.inr (i,c))) b := by
    change row (times Eq S) (fun y => f (.inr y)) (i,b) = _
    rw [prodRow]
    simp [row]
  rw [r₀,Fintype.sum_prod_type]
  congr 1
  trans ∑ j, if j=i then ∑ a, f (.inl (j,a)) else 0
  · apply sum_congr rfl
    intro j _; by_cases h : j=i <;> simp [graph,adj,h]
  · simp

def profile (I A B : Type) (x y : ℝ) : W I A B → ℝ
  | .inl _ => x
  | .inr _ => y

theorem rowL (x y : ℝ) (i : I) (a : A) :
    row (graph C H t).Adj (profile I A B x y) (.inl (i,a)) =
      r*x + Fintype.card B*y := by
  rw [left]; simp only [profile,constRow C.good.reg,sum_const,card_univ,nsmul_eq_mul]

theorem rowR (x y : ℝ) (i : I) (b : B) :
    row (graph C H t).Adj (profile I A B x y) (.inr (i,b)) =
      s*y + Fintype.card A*x := by
  rw [right]; simp only [profile,constRow H.reg,sum_const,card_univ,nsmul_eq_mul]

include C in
theorem fixed (f : I × A → ℝ) (z : ∀ i a b, row R f (i,a) = row R f (i,b))
    (i : I) (a b : A) : f (i,a) = f (i,b) := by
  obtain ⟨p,h,flat,eq⟩ := C.inside i a b
  rw [← eq]
  apply eqRow C.good.inj (f:=f) (g:=fun x => f (p x)) _ (i,a)
  intro x
  trans row R f (p x)
  · have id' : (p x).1 = x.1 := flat x
    exact (z x.1 x.2 (p x).2).trans (by rw [← id'])
  unfold row
  rw [← Equiv.sum_comp p]
  apply sum_congr rfl
  intro y _
  simp only [h x y]

def balance (A B : Type) [Fintype A] [Fintype B] (r s : ℝ) :=
  r*s = Fintype.card A*(Fintype.card B:ℝ)

end Bundle

end NutInc
