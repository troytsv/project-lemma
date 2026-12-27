module

public import Proof.LinearRope
public import Proof.Strand

@[expose] public section

namespace Thin.Cord
open Fold

/-- Place a different auxiliary between each consecutive pair of marks.
    There is no closing edge, so a singleton consumes no auxiliary. -/
theorem expand {r a : Int} {A E : Zone} {s t : Dot} (Q : Trace Dot)
    (fs : Q.first = s) (ft : Q.last = t) (covers : ∀ p, Q.Has p ↔ A p)
    (f : Nat → Dot)
    (aux : ∀ i, i+1 < Q.n → E (f i) ∧ Leg r a (Q.f i) (f i) ∧
      Leg r a (Q.f (i+1)) (f i))
    (inj : ∀ i j, i+1 < Q.n → j+1 < Q.n → f i = f j → i = j) :
    Chain r a A E s t := by
  have pos := Q.pos
  let T : Trace Place := {
    n := 2*Q.n-1
    f := fun i => if i%2 = 0 then .inl (Q.f (i/2)) else .inr (f (i/2))
    pos := by omega
    unique := by
      intro i j hi hj eq
      split at eq <;> split at eq
      · have h := Q.unique (i := i/2) (j := j/2) (by omega) (by omega) (Sum.inl.inj eq)
        omega
      · cases eq
      · cases eq
      have h := inj (i/2) (j/2) (by omega) (by omega) (Sum.inr.inj eq)
      omega
  }
  have even (i : Nat) : T.f (2*i) = .inl (Q.f i) := by
    dsimp only [T]
    rw [ite_eq_left (by omega),show 2*i/2 = i by omega]
  have forward (i : Nat) (hi : i+1 < 2*Q.n-1) : Step (Leg r a) (T.f i) (T.f (i+1)) := by
    have hit := aux (i/2) (by omega)
    dsimp only [T]
    by_cases h : i%2 = 0
    · rw [ite_eq_left h,ite_eq_right (by omega),show (i+1)/2 = i/2 by omega]
      exact hit.2.1
    rw [ite_eq_right h,ite_eq_left (by omega),show (i+1)/2 = i/2+1 by omega]
    exact hit.2.2
  refine ⟨T,⟨?_,?_,?_,?_,?_⟩,fun _ _ h => False.elim h⟩
  · exact (even 0).trans (congrArg Sum.inl fs)
  · change T.f (2*Q.n-1-1) = .inl t
    rw [show 2*Q.n-1-1 = 2*(Q.n-1) by omega,even]
    exact congrArg Sum.inl ft
  · intro p
    rw [← covers p]
    constructor
    · rintro ⟨i,hi,eq⟩
      change i < 2*Q.n-1 at hi
      dsimp only [T] at eq
      split at eq
      · exact ⟨i/2,by omega,Sum.inl.inj eq⟩
      cases eq
    rintro ⟨i,hi,rfl⟩
    exact ⟨2*i,show 2*i < 2*Q.n-1 by omega,even i⟩
  · rintro q ⟨i,hi,eq⟩
    change i < 2*Q.n-1 at hi
    dsimp only [T] at eq
    split at eq
    · cases eq
    exact (Sum.inr.inj eq) ▸ (aux (i/2) (by omega)).1
  rintro x y ⟨i,j,hi,hj,h,rfl,rfl⟩
  change i < 2*Q.n-1 at hi
  change j < 2*Q.n-1 at hj
  rcases h with e | e
  · rw [← e]
    exact forward i (by omega)
  rw [← e]
  exact Regular.symmetric _ (forward j (by omega))

end Thin.Cord
