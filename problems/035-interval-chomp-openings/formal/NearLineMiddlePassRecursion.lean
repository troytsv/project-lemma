import NearLineMiddlePassField
namespace NearPass
open Interval NearRim
noncomputable section

variable {a c x : Nat} {P : Board} {y : Bool}

def z (a : Nat) := 3*a-3
def lastC (a : Nat) := 3*a-1
def lastOdd (a : Nat) := 3*a-6

/-- The lower game after Y or O. The locked E interval need not include either
    of the two positions at T and T+1. -/
structure Replies (a c : Nat) : Prop where
  other : ∀ y P, After a c y P →
    (goodAt a c off P (move a (!y)) ↔ otherExit (read a P))
  pen : ∀ y P, After a c y P →
    (goodAt a c off P (z a) ↔ zExit (read a P))
  last : ∀ y P, After a c y P →
    (goodAt a c off P (lastC a) ↔ (!y && xExit (read a P)))
  rest : ∀ y P, After a c y P → ∀ x, x<4*a-3 → x≠move a (!y) →
    x≠z a → x≠lastC a → ¬goodAt a c off P x
  breakLow : ∀ y P, After a c y P → ∀ x, low a c y≤x → x<5*a-6 →
    goodAt a c off (cut a c P x) (lastOdd a)

theorem escapes (s : Size a c) (r : Replies a c) (h : After a c y P) :
    (∃ x, x<4*a-3 ∧ goodAt a c off P x) ↔ alerts y (read a P) := by
  have := s.width; have := s.offset
  unfold alerts
  rw [Bool.or_eq_true,Bool.or_eq_true,←r.pen _ _ h,←r.other _ _ h,←r.last _ _ h]
  constructor
  · rintro ⟨x,u,v⟩
    by_cases e : x=move a (!y)
    · exact .inl (.inr (e ▸ v))
    by_cases f : x=z a
    · exact .inl (.inl (f ▸ v))
    by_cases g : x=lastC a
    · exact .inr (g ▸ v)
    exact False.elim (r.rest _ _ h _ u e f g v)
  rintro ((v | v) | v)
  · exact ⟨_,by unfold z;omega,v⟩
  · exact ⟨_,by unfold move;split <;> omega,v⟩
  · exact ⟨_,by unfold lastC;omega,v⟩

theorem solved (s : Size a c) (r : Replies a c) (h : After a c y P) :
    Loss a c off P ↔ listed y (read a P) := by
  induction e : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have recStep (i : Fin 9) (u : P (point a i)) :
        Loss a c off (cut a c P (point a i)) ↔ listed y (remove (read a P) i) := by
      rw [←step s]
      have := s.width; have := s.offset
      exact ih _ (e ▸ dropSize a c u (5*a) (by unfold point;split <;> omega))
        (pack_preserved s h i) rfl
    rw [recursion,nine _ _ (clips s h),←escapes s r h]
    constructor
    · rintro ⟨_,v⟩
      refine ⟨fun ⟨x,_,w⟩ => v ⟨x,w⟩,?_⟩
      intro i p t
      have u := (read_true i).mp p
      exact v ⟨_,u,(recStep i u).mpr t⟩
    rintro ⟨v,w⟩
    refine ⟨fun k=>k,?_⟩
    rintro ⟨x,p,t⟩
    by_cases b : x<4*a-3
    · exact v ⟨x,b,p,t⟩
    rcases partition s h p (Nat.le_of_not_lt b) with ⟨l,u⟩ | ⟨i,rfl⟩
    · exact (recursion.mp t).2 ⟨_,r.breakLow _ _ h _ l u⟩
    exact w i ((read_true i).mpr p) ((recStep i p).mp t)

#print axioms solved
end
end NearPass
