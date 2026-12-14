module

public import Deletion019.ThreeCases
public import Deletion019.CheckA
public import Deletion019.CheckB
public import Deletion019.CheckC

@[expose] public section

namespace SharpDeletion
open Finset Score27Path

theorem remaining {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p=0 ∨ p.Prime ∧ 29 ≤ p) : PilotD.ThreeCases K := by
  intro x y B e hc hf hs hd
  rcases e with a|b|c
  · subst B
    exact PilotA.exclude p hp x y ⟨hc,hf,hs,hd⟩
  · subst B
    exact PilotB.exclude p hp x y ⟨hc,hf,hs,hd⟩
  · subst B
    exact PilotC.exclude p hp x y ⟨hc,hf,hs,hd⟩

/-- Six distinct integers, with all ordered pairs including the diagonal. -/
theorem integer_deletion (A : Finset ℤ) (hc : A.card = 6)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 :=
  PilotD.integer_remaining.mpr (remaining 0 (.inl rfl)) A hc hf hs

/-- Six distinct elements of any prime field. No lower bound on the prime. -/
theorem prime_deletion (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hc : A.card = 6)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 27) :
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ 21 :=
  (PilotD.prime_remaining p).mpr (fun hp => remaining p (.inr ⟨Fact.out,hp⟩)) A hc hf hs

def Universal (m n : ℕ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) →
    ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ m →
    ∃ z ∈ A, (((A.erase z) ×ˢ (A.erase z)).image (fun q => 2*q.1-q.2)).card ≤ n

private theorem specialize {m n : ℕ} (h : Universal m n) : PilotD.Bound m n := by
  intro p inst A a d u w he
  exact h p A

theorem sharp_input (m : ℕ) : Universal m 21 ↔ m ≤ 27 := by
  constructor
  · exact fun h => (PilotD.sharp_input m).mp (specialize h)
  · intro hm p inst A hc hf hs
    exact prime_deletion p A hc hf (hs.trans hm)

theorem sharp_output (n : ℕ) : Universal 27 n ↔ 21 ≤ n := by
  constructor
  · exact fun h => (PilotD.sharp_output n).mp (specialize h)
  · intro hn p inst A hc hf hs
    obtain ⟨z,hz,h⟩ := prime_deletion p A hc hf hs
    exact ⟨z,hz,h.trans hn⟩

#print axioms remaining
#print axioms integer_deletion
#print axioms prime_deletion
#print axioms sharp_input
#print axioms sharp_output
end SharpDeletion
