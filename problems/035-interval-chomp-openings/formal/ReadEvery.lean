import AtlasFull

namespace CheckEvery
open JournalSix

theorem raw : (∀ a c : Nat, 0<c → c<a → 4*c≤a+3 →
    (Wins a c .A (S a c) ↔ (c%2=1 ∧ a%2=1) ∨ c=6 ∨ (c=8 ∧ a%2=0) ∨
      (c%2=0 ∧ 10≤c)) ∧
    (Wins a c .B (S a c) ↔ (c%2=1 ∧ a%2=0) ∨ c=2 ∨ c=4 ∨ (c=8 ∧ a%2=1)) ∧
    (∀ x,
      (0<x ∧ (∃ L:List Nat,L.sum=x ∧ ∀ g∈L,a≤g ∧ g≤2*a-c) ∧
        Physical.Lost a c (fun y => (0<y ∧ Physical.Sum a c y) ∧
          (y<x ∨ ¬∃ T:List Nat,T.sum=y-x ∧ ∀ h∈T,a≤h ∧ h≤2*a-c))) ↔
     (c%2=1 ∧ a%2=1 ∧ a≤x ∧ x≤2*a-c ∧ x%2=1) ∨
     (c=6 ∧ ((a%2=1 ∧ x=11*a-8) ∨ (a%2=0 ∧ x=16*a-26))) ∨
     (c%2=0 ∧ 8≤c ∧ a%2=0 ∧ (x=15*a-4*c-1 ∨ x=16*a-4*c-2)) ∨
     (c%2=0 ∧ 10≤c ∧ a%2=1 ∧ ∃ j, j+1<c/2 ∧ x=15*a-2*c-2+2*j))) ∧
    (∀ c : Nat, 0<c →
      ((∃ b, ∀ a : Nat, b≤a → (Wins a c .A (S a c) ↔ a%2=1 ∧ c%2=1)) ↔
        c%2=1 ∨ c=2 ∨ c=4)) ∧
    (∀ c t : Nat, 6≤c → c%2=0 →
       ((∀ a : Nat, c<a → t≤a → (Wins a c .A (S a c) ↔ (c≠8 ∨ a%2=0))) ↔ 4*c≤t+3)) ∧
    (∀ c : Nat, 6≤c → c%2=0 → Wins (4*c-4) c .B (S (4*c-4) c) ∧
       ¬∃ x, Physical.start (4*c-4) c x) := by
  refine ⟨Interval.Atlas.literal Interval.Atlas.complete,Interval.Atlas.conjectured,?_,?_⟩
  · intro c t hc pe
    rw [←(Interval.Atlas.sharp c t hc pe).1]
    have r (a : Nat) : Interval.winner a c ↔ (c≠8 ∨ a%2=0) := by unfold Interval.winner;omega
    unfold Interval.Onset.correctFrom
    simp only [r]
  intro c hc pe
  have z := Interval.Onset.previous hc pe (by omega) (Interval.Atlas.boundary c hc pe)
  exact ⟨z.1,z.2.2⟩

#print axioms raw
end CheckEvery
