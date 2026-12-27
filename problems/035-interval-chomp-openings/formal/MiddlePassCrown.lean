import MiddlePassCases
namespace MiddlePass
open Interval Rim Classical
noncomputable section
variable {a c : Nat} {P : Board} {y : Bool}

/-- Crown lines 28 and 22, 21 and 53, then 19, 51, 83 and 115.
    The lower E interval is full up to T, so only these lines are needed. -/
def L (a c : Nat) (y : Bool) (P : Board) :=
  pop P (low a c y) (5*a-4)%2=1

structure Crown (a c : Nat) : Prop where
  lastY : ∀ P, After a c true P → ¬goodAt a c off P (lastC a)
  pen : ∀ y P, After a c y P →
    (goodAt a c off P (z a) ↔ L a c y P ∧ ¬P (5*a-4))
  other : ∀ y P, After a c y P →
    (goodAt a c off P (move a (!y)) ↔ L a c false P ∧
      (if P (4*a-3) then P (5*a-4) ∧ P (5*a-3) else ¬P (5*a-4)))
  last : ∀ P, After a c false P →
    (goodAt a c off P (lastC a) ↔ L a c false P ∧
      (if P (4*a-2) then
        if P (4*a-3) then ¬P (5*a-4) ∧ (P (5*a-3) ↔ P (5*a-2)) else P (5*a-4)
       else if P (4*a-3) then P (5*a-4) ∧ P (5*a-3) else ¬P (5*a-4)))

theorem equalPair (s : Size a c) (h : After a c y P) (t : Bool) (u : t=true → y=true) :
    L a c t P ↔ (P (5*a-6) ↔ P (5*a-5)) := by
  have := s.width;have := s.offset;have := s.even
  have e : low a c y ≤ low a c t ∧ low a c t<5*a-6 ∧ (5*a-6-low a c t)%2=1 := by
    unfold low move
    cases y <;> cases t <;> simp at * <;> omega
  unfold L
  rw [show 5*a-4=5*a-6+1+1 by omega,pop,pop,
    ite_eq_left (Nat.le_of_lt e.2.1),ite_eq_left (show low a c t ≤ 5*a-6+1 by omega),
    popfull (fun z l v=>h.full _ (by omega) v),
    show 5*a-6+1=5*a-5 by omega]
  rcases digit P (5*a-6) with w|w <;> rcases digit P (5*a-5) with j|j <;>
    obtain ⟨_,_⟩ := w <;> obtain ⟨_,_⟩ := j <;> simp_all <;> omega

theorem ifOn (p : Prop) [Decidable p] (u v : Bool) :
    ((if p then u else v) = true) ↔ (if p then u=true else v=true) := by
  by_cases h : p <;> simp [h]

theorem eqB (x y : Bool) : (x == y) ↔ (x ↔ y) := by cases x <;> cases y <;> decide

theorem crownLaw (s : Size a c) (p : Prefix a c) (g : Crown a c) : Replies a c := by
  have := s.width;have := s.offset
  have b₀ : point a 0=4*a-3 := rfl
  have b₁ : point a 1=4*a-2 := by unfold point; split <;> omega
  have e₀ : point a 3=5*a-6 := by unfold point; split <;> omega
  have e₁ : point a 4=5*a-5 := by unfold point; split <;> omega
  have e₂ : point a 5=5*a-4 := by unfold point; split <;> omega
  have e₃ : point a 6=5*a-3 := by unfold point; split <;> omega
  have e₄ : point a 7=5*a-2 := by unfold point; split <;> omega
  refine ⟨?_,?_,?_,fun _ _ h _ u e f j=>remaining s p h u e f j,
    fun _ _ h _ l v=>cornerBreak s p h l v⟩
  · intro y P h
    rw [g.other _ _ h,equalPair s h _ (by simp)]
    simp only [otherExit,Bool.and_eq_true,ifOn,eqB,boolNot,read_true,b₀,e₀,e₁,e₂,e₃]
  · intro y P h
    rw [g.pen _ _ h,equalPair s h _ id]
    simp only [zExit,Bool.and_eq_true,eqB,boolNot,read_true,e₀,e₁,e₂]
  intro y P h
  cases y
  · rw [g.last _ h,equalPair s h _ id]
    simp only [xExit,Bool.and_eq_true,ifOn,eqB,boolNot,read_true,b₀,b₁,e₀,e₁,e₂,e₃,e₄,
      Bool.not_false,true_and]
  simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,iff_false]
  exact g.lastY _ h

end
end MiddlePass
