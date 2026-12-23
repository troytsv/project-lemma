module

public import Lemma029.Pairs

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ}

theorem touchReg : regular (touch (n:=n)) (2*(n-2:ℝ)) := by
  intro p
  have z := doubleStar (n:=n) (fun _ => 1) p
  simp only [funext (starConst (n:=n) 1),endsConst] at z
  linarith

theorem starTouch (g : Pair n → ℝ) (i : Fin n) :
    starSum (row touch g) i = (n-4:ℝ)*starSum g i + ∑ j, starSum g j := by
  have e : row touch g = fun p => 1*ends (starSum g) p + (-2)*g p := by
    funext p; rw [doubleStar]; ring
  rw [e,starLinear,starEnds]
  ring

theorem faithfulOfConst {A : Type} [Fintype A] {R : Rel A} {r : ℝ}
    (reg : regular R r) (pos : 0 < r)
    (prop : ∀ f : A → ℝ, (∀ i, row R f i = 0) → ∀ i j, f i = f j) :
    faithful R := by
  intro f e i
  have z := e i
  have c : f = fun _ => f i := funext (fun j => prop f e j i)
  conv at z => lhs; arg 2; rw [c]
  rw [constRow reg] at z
  exact (mul_eq_zero.mp z).resolve_left pos.ne'

theorem touchInj (hn : 5≤n) : faithful (touch (n:=n)) := by
  have hv : (5:ℝ) ≤ n := by exact_mod_cast hn
  apply faithfulOfConst touchReg (by linarith)
  intro f e p q
  have s (i : Fin n) : (n-4:ℝ)*starSum f i + ∑ j, starSum f j = 0 := by
    rw [← starTouch,show row touch f = fun _ => 0 from funext e,starConst,mul_zero]
  have h (i j : Fin n) : starSum f i = starSum f j := by
    apply mul_left_cancel₀ (show (n-4:ℝ) ≠ 0 by linarith)
    linarith [s i,s j]
  obtain ⟨i,j,a,rfl⟩ := shape p
  obtain ⟨k,l,b,rfl⟩ := shape q
  have x := doubleStar f (edge i j a)
  have y := doubleStar f (edge k l b)
  rw [endsEdge,e] at x y
  linarith [h i k,h j l]

theorem cardReal (hn : 5≤n) :
    (Fintype.card (Pair n):ℝ) * 2 = n*(n-1:ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    have e : (m+1) * m = (m+1).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq m 1
    rw [cardPair]
    push_cast
    rw [add_sub_cancel_right]
    exact_mod_cast e.symm

theorem disjointReg (hn : 5≤n) : regular (apart (n:=n)) (((n:ℝ)-2)*(n-3)/2) := by
  intro p
  rw [apartRow,funext (starConst (n:=n) 1),endsConst,sum_const,card_univ,nsmul_eq_mul]
  linarith [cardReal hn]

theorem starApart (g : Pair n → ℝ) (i : Fin n) :
    starSum (row apart g) i =
      (3-n:ℝ)*starSum g i + ((n-1:ℝ)*(∑ p, g p) - ∑ j, starSum g j) := by
  have e : row apart g = fun p => 1*(∑ q, g q) + 1*((-1)*ends (starSum g) p + 1*g p) := by
    funext p; rw [apartRow]; ring
  rw [e,starLinear,starConst,starLinear,starEnds]
  ring

theorem disjointInj (hn : 5≤n) : faithful (apart (n:=n)) := by
  have hv : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0:ℝ) < n-2 := by linarith
  have h₂ : (0:ℝ) < n-3 := by linarith
  apply faithfulOfConst (disjointReg hn) (by positivity)
  intro f e p q
  have s (i : Fin n) := starApart f i
  have d (i j : Fin n) : starSum f i = starSum f j := by
    have a := s i; have b := s j
    rw [show row apart f = fun _ => 0 from funext e,starConst,mul_zero] at a b
    apply mul_left_cancel₀ (show (3:ℝ)-n ≠ 0 by linarith); linarith
  obtain ⟨i,j,r,rfl⟩ := shape p
  obtain ⟨k,l,t,rfl⟩ := shape q
  have x := e (edge i j r)
  have y := e (edge k l t)
  rw [apartRow,endsEdge] at x y
  linarith [d i k,d j l]

end NutInc
