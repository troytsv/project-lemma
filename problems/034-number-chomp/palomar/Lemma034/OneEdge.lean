module

public import Lemma034.FirstGap

@[expose] public section

namespace Chomp.Chain
open Numbers Box Series

variable {U V A B : Pool} {z t n : Nat}

theorem boxeq (eq : ∀ i, i<n → (A i ↔ B i)) : num n A = num n B :=
  same fun i h => congrArg one (propext (eq i h))

theorem empty (p : ∀ i, ¬A i) : num n A = 0 := by
  have e : num n A = tot n (fun _ => 0) := same fun i _ => miss (p i)
  rw [e,uniform,Nat.mul_zero]

theorem leastOne {i : Nat} (l : i<n) (p : A i) : 0<num n A := by
  have h : one (A i) ≤ num n A := piece l (fun j => one (A j))
  rw [hit p] at h
  omega

theorem strip (l : z<n) (p : A z)
    (eq : ∀ i, B i ↔ A i ∧ i≠z) : num n A = num n B + 1 := by
  have sel : num n (fun i => A i ∧ i=z) = 1 := by
    unfold num
    rw [uniqueSum l,hit ⟨p,rfl⟩]
    exact fun j _ h => miss (fun b => h b.2)
  have ex := splitNum n A (fun i => i=z)
  have e : num n (fun i => A i ∧ ¬i=z) = num n B :=
    boxeq fun i _ => (eq i).symm
  rw [sel,e] at ex
  omega

end Chomp.Chain
