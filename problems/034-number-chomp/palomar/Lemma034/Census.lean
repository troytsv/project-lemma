module

public import Lemma034.Graphs

@[expose] public section

namespace Chomp.Chain
open Numbers Box Series
variable {n m : Nat} {P Q R : Pool}

theorem around (e : ∀ i, P i ↔ Q i ∨ R i)
    (u : ∀ i, Q i → ¬R i) :
    num n P=num n Q+num n R := by
  have t := splitNum n P Q
  have a : num n (fun i => P i ∧ Q i) = num n Q := boxeq fun i _ =>
    ⟨And.right,fun x => ⟨(e i).mpr (.inl x),x⟩⟩
  have b : num n (fun i => P i ∧ ¬Q i) = num n R := by
    apply boxeq
    intro i _
    exact ⟨fun x => ((e i).mp x.1).resolve_left x.2,
      fun x => ⟨(e i).mpr (.inr x),fun y => u i y x⟩⟩
  rw [a,b] at t
  exact t.symm

theorem mapped (f : Nat → Nat) (a : ∀ i, Q i → i<m) (b : ∀ i, Q i → f i<n)
    (e : ∀ z, P z ↔ ∃ i,Q i ∧ z=f i) (u : ∀ i j, Q i → Q j → f i=f j → i=j) :
    num n P=num m Q := by
  apply Nat.le_antisymm
  · apply inject (fun z i => z=f i)
    · intro z _ t
      obtain ⟨i,d,w⟩ := (e z).mp t
      exact ⟨i,a i d,d,w⟩
    · exact fun _ _ _ _ _ _ g _ _ _ h => g.trans h.symm
  · apply inject (fun i z => z=f i)
    · exact fun i _ v => ⟨_,b i v,(e _).mpr ⟨i,v,rfl⟩,rfl⟩
    · exact fun _ _ _ i _ p s j _ q t => u i j p q (s.symm.trans t)

end Chomp.Chain
