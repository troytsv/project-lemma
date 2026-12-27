module

public import Lemma034.FourBalance

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f : Nat → Nat}
variable {Q : Quad} {Bv : Nat → Quad} {F : Nat → Nat → Nat}

theorem partialSize (e : ∀ i, i<n → U i → A i) : num n U≤num n A := by
  apply Box.inject (fun i j => i=j)
  · exact fun i a b => ⟨i,a,e _ a b,rfl⟩
  intro j _ _ i _ _ v k _ _ t
  exact v.trans t.symm

theorem doubleBound {V : Pool} (e : ∀ i, i<n → U i → A i ∨ V i) :
    num n U≤num n A+num n V := by
  rw [← splitNum n U A]
  exact Nat.add_le_add (partialSize fun _ _ t => t.2)
    (partialSize fun _ a t => (e _ a t.1).resolve_left t.2)

theorem aRank (v : k<num n A) : ∃ i, i<n ∧ A i ∧ num i A=k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k v)
  | succ n ih =>
    by_cases r : k<num n A
    · obtain ⟨i,t,a,h⟩ := ih r
      exact ⟨i,by omega,a,h⟩
    change k<num n A+Box.one (A n) at v
    by_cases g : A n
    · rw [Box.hit g] at v
      exact ⟨n,by omega,g,by omega⟩
    rw [Box.miss g] at v
    omega

theorem choose (A : Pool) (n : Nat) :
    ∃ f : Nat → Nat, (∀ i, i<num n A → f i<n ∧ A (f i)) ∧
      ∀ i j, i<num n A → j<num n A → f i=f j → i=j := by
  classical
  let f := fun i => if t : i<num n A then (aRank t).choose else 0
  have r (i : Nat) (t : i<num n A) : f i<n ∧ A (f i) ∧ num (f i) A=i := by
    simp only [f,dite_eq_left t]
    exact (aRank t).choose_spec
  refine ⟨f,fun i t => ⟨(r i t).1,(r i t).2.1⟩,?_⟩
  intro i j p q e
  exact (r i p).2.2.symm.trans ((congrArg (fun z => num z A) e).trans (r j q).2.2)
end Chomp.Marks4
