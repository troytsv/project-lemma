module

public import Deletion019.DSharp
public import Deletion019.FourCases

@[expose] public section

namespace PilotD
open Finset Score27Path

/-- After both overlaps have been excluded, the three remaining normalized sets. -/
def ThreeCases (K : Type) [Field K] [DecidableEq K] : Prop :=
  ∀ x y : K, ∀ B : Finset K,
    (B = {0,1,x,x+1,y,y+2} ∨ B = {0,1,x,x+2,y,y+2} ∨ B = {0,1,x,x+2,y,y+4}) →
    B.card = 6 →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a+c = 2*b → a=b) →
    ((B ×ˢ B).image (fun q => 2*q.1-q.2)).card = 27 →
    (∀ z ∈ B, (((B.erase z) ×ˢ (B.erase z)).image (fun q => 2*q.1-q.2)).card = 22) →
    False

theorem reduce {K : Type} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    (hp : p=0 ∨ p.Prime ∧ 29 ≤ p) : FourCases K ↔ ThreeCases K := by
  constructor
  · intro h x y B hb
    exact h x y B (by tauto)
  · intro h x y B hb hc hf hs hd
    by_cases he : B = {0,1,4,x,x+2,y}
    · subst B
      exact excludes_D p hp x y ⟨hc,hf,hs,hd⟩
    exact h x y B (by tauto) hc hf hs hd

theorem integer_remaining : Deletion ℤ ↔ ThreeCases ℚ :=
  integer_iff.trans (reduce 0 (.inl rfl))

theorem prime_remaining (p : ℕ) [Fact p.Prime] :
    Deletion (ZMod p) ↔ (29 ≤ p → ThreeCases (ZMod p)) := by
  rw [prime_iff]
  exact ⟨fun h hp => (reduce p (.inr ⟨Fact.out,hp⟩)).mp (h hp),
    fun h hp => (reduce p (.inr ⟨Fact.out,hp⟩)).mpr (h hp)⟩

#print axioms SharedD.fit_image
#print axioms SharedD.excludes
#print axioms SharedD.no_image
#print axioms SharedD.Sat.collision
#print axioms SharedD.Sat.no_third
#print axioms SharedD.Sat.no_compression
#print axioms SharedD.Sat.no_bad
#print axioms SharedD.Sat.more
#print axioms SharedD.Sat.line
#print axioms SharedD.crossing
#print axioms SharedD.exclude_chart
#print axioms validD
#print axioms sizesD
#print axioms changed
#print axioms verified
#print axioms excludes_D
#print axioms normalized
#print axioms prime_chartD
#print axioms integer_chartD
#print axioms d27
#print axioms d28
#print axioms sharp_input
#print axioms sharp_output
#print axioms reduce
#print axioms integer_remaining
#print axioms prime_remaining
end PilotD
