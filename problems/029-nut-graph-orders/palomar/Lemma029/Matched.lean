module

public import Lemma029.Balanced

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc


open Nut19

/-- The halves are exactly the two orbits. The specified bijection between
    them identifies their induced graphs, but no automorphism exchanges them. -/
def Matched (N k : ℕ) : Prop :=
  ∃ (W U : Type) (fin : Fintype W) (G : SimpleGraph W) (e : (U ⊕ U) ≃ W),
    @Fintype.card W fin = N ∧ @IsNut W fin G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧
    (∀ x, @degree W fin G x = k) ∧
    (∀ a b, G.Adj (e (.inl a)) (e (.inl b)) ↔ G.Adj (e (.inr a)) (e (.inr b))) ∧
    (∀ a b, ¬∃ f : G ≃g G, f (e (.inl a)) = e (.inr b))

variable {n : ℕ} {Z : Type} [Fintype Z] {U : Rel Z} {z : ℝ}

abbrev LeftIndex (n : ℕ) (Z : Type) := Fin n × Pair n × Z
abbrev RightIndex (n : ℕ) (Z : Type) := Pair n × Fin n × Z

def correspondence (n : ℕ) (Z : Type) : LeftIndex n Z ≃ RightIndex n Z where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem matched [Nonempty Z] (d : Rule) (hn : 5 ≤ n) (H : Good U z)
    (eq : d.val n*z = (n:ℝ)*Fintype.card Z) :
    Matched (2*n*n.choose 2*Fintype.card Z) (4*n.choose 2*Fintype.card Z) := by
  have pn : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have pe : Nonempty (Pair n) := ⟨edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)⟩
  let F := (d.good hn).timesGood H
  have J : Good (clique (Fin n)) (n-1:ℝ) := by
    have t := cliqueGood (Fin n) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at t; exact t
  let S := J.timesGood H
  have u := twicePairs (show 1≤n by omega)
  have bal : balanced d (Pair n × Z) (Fin n × Z) n (d.val n*z) (((n:ℝ)-1)*z) := by
    rw [balanced,Fintype.card_prod,Fintype.card_prod,cardPair,Fintype.card_fin]
    push_cast
    rw [eq]
    linear_combination n*(Fintype.card Z:ℝ)^2*u - (n:ℝ)*(n-1:ℝ)*Fintype.card Z*eq
  obtain ⟨a,b,c⟩ := pointPair d hn F S bal
  refine ⟨_,LeftIndex n Z,inferInstance,graph d n F S,
    Equiv.sumCongr (Equiv.refl _) (correspondence n Z),?_,a,b,c,?_,?_,?_⟩
  · simp only [V,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,cardPair]
    ring
  · rintro (⟨i,p,t⟩ | ⟨p,i,t⟩)
    · rw [degPoint,Fintype.card_prod,Fintype.card_fin,eq]
      push_cast
      linear_combination -2*(Fintype.card Z:ℝ)*u
    · rw [degPair d hn,Fintype.card_prod,cardPair]
      push_cast
      linear_combination -(Fintype.card Z:ℝ)*u + ((n:ℝ)-1)*eq
  · rintro ⟨i,p,a⟩ ⟨j,q,b⟩
    change (i ≠ j ∧ d.link p q ∧ U a b) ↔ (d.link p q ∧ i ≠ j ∧ U a b)
    exact and_left_comm
  · rintro ⟨i,p,a⟩ ⟨j,q,b⟩ ⟨f,e⟩
    have h := byIncidence d hn F S bal f (.inl (i,p,a))
    change f (.inl (i,p,a)) = .inr (q,j,b) at e
    simp [e,color] at h

theorem matched180 : Matched 180 60 := by
  have h := matched .disj (n:=6) (by decide) (diagGood (Fin 1)) (by norm_num [Rule.val])
  rw [Fintype.card_fin,show Nat.choose 6 2 = 15 by decide] at h
  exact h

theorem regularFamily (v h : ℕ) (hv : 5≤v) (hh : 1≤h) :
    let t := pack (v*h) ((v-4)*h)
    Matched (2*v*v.choose 2*t) (4*v.choose 2*t) := by
  obtain ⟨a,⟨Z,f,w,c,R,H⟩,e⟩ := packReal (v*h) (Nat.mul_pos (by omega) hh) ((v-4)*h)
  dsimp only
  rw [← c]
  apply matched .meet hv H
  rw [c,Rule.val]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 4≤v)] at e
  push_cast at e
  apply mul_right_cancel₀ (show (h:ℝ)≠0 by positivity)
  linear_combination -e

end NutInc
