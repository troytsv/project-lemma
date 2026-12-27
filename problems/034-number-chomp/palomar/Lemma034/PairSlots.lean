module

public import Lemma034.SingleTop

@[expose] public section

namespace Chomp.Spikes
open Numbers Series Fan Exchange Box
variable {S U V A B : Pool} {m N x y p q i j k z : Nat}

def pairOn (A : Pool) (r : Nat → Nat) :=
  ∀ i, A i → A (r i) ∧ r i≠i ∧ r (r i)=i

def extend (x y : Nat) (r : Nat → Nat) (i : Nat) :=
  if i=x then y else if i=y then x else r i

def dropTwo (A : Pool) (x y : Nat) : Pool := fun i => A i ∧ i≠x ∧ i≠y

theorem across {r : Nat → Nat} (a : A x) (b : A y) (e : x≠y)
    (h : pairOn (dropTwo A x y) r) :
    pairOn A (extend x y r) ∧ pairOn (dropTwo A x y) (extend x y r) := by
  have s : pairOn (dropTwo A x y) (extend x y r) := by
    intro i u
    obtain ⟨l,j,k⟩ := h _ u
    change _ ∧ _≠x ∧ _≠y at l u
    simp only [extend,ite_eq_right u.2.1,ite_eq_right u.2.2,ite_eq_right l.2.1,ite_eq_right l.2.2]
    exact ⟨l,j,k⟩
  refine ⟨?_,s⟩
  intro i v
  by_cases hx : i=x
  · subst i
    simp [extend,b,Ne.symm e]
  by_cases hy : i=y
  · subst i
    simp [extend,e,a,hx]
  obtain ⟨l,j,k⟩ := s i ⟨v,hx,hy⟩
  exact ⟨l.1,j,k⟩

theorem can_pair (bd : ∀ i, A i → i<N) (p : num N A % 2=0) :
    ∃ r, pairOn A r := by
  generalize h : num N A = t at *
  revert A
  revert p
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro p A bd h
    by_cases h0 : ∃ x, A x
    · obtain ⟨x,a⟩ := h0
      obtain ⟨y,b,e⟩ := others (bd x a) a (by omega)
      have c := take_one (V:=fun i => A i ∧ i≠x) (bd x a) a fun _ _ => Iff.rfl
      have d := take_one (V:=dropTwo A x y) (U:=fun i => A i ∧ i≠x)
        (bd y b) ⟨b,e⟩ (fun _ _ => and_assoc.symm)
      obtain ⟨r,v⟩ := ih (num N (dropTwo A x y)) (by omega) (by omega)
        (A:=dropTwo A x y) (fun i u => bd i u.1) rfl
      exact ⟨_,(across a b (Ne.symm e) v).1⟩
    exact ⟨id,fun i v => False.elim (h0 ⟨i,v⟩)⟩

def Cut (S U : Pool) (i j : Nat) := remove S (remove S U i) j

end Chomp.Spikes
