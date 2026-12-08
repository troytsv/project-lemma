module

public import Petersen016.Proof.Nonbipartite
public import Petersen016.Proof.KnownCases

@[expose] public section

namespace PetersenGap.Classification

/-- The three values from Conjecture 4.1, including its two exceptional graphs. -/
def value (n k : ℕ) : ℕ :=
  if (n,k)=(3,1) ∨ (n,k)=(6,2) then 4 else if Even n ∧ Odd k then 2 else 3

theorem gapNumber {n k : ℕ} (hk : 0<k) (hn : 2*k<n) :
    IsLeast {q : ℕ | HasGapLabeling (petersen n k) q} (value n k) := by
  unfold value
  split
  next h =>
    rcases h with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact exception_three_one_exact
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact exception_six_two_exact
  next h =>
    split
    next p => exact bipartite_exact hk hn p.1 p.2
    next p =>
      apply nonbipartite hk hn _ (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
      rcases Nat.even_or_odd n with he|ho
      · exact Or.inr (Nat.not_odd_iff_even.mp (fun hko => p ⟨he,hko⟩))
      · exact Or.inl ho

end PetersenGap.Classification

