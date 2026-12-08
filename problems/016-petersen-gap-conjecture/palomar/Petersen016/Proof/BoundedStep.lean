module

public import Petersen016.Proof.CharacterDefs

@[expose] public section

namespace PetersenGap.Character

/-- At bounded steps the rational choices specialize to linear integer arithmetic. -/
theorem bounded_step {n k : ℕ} (hn : 90 ≤ n) (hk : 0 < k) (hb : k < 12) (h2 : k ≠ 2) :
    Outer n k ∨ Inner n k := by
  have H : (90:ℤ) ≤ n := by exact_mod_cast hn
  interval_cases k
  · right
    refine ⟨(n:ℤ)/2, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num <;> omega
  · contradiction
  · right
    refine ⟨(n:ℤ)/2, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num <;> omega
  · left
    refine ⟨(3*(n:ℤ)+4)/8, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨4, ?_⟩⟩ <;> norm_num <;> omega
  · right
    refine ⟨(n:ℤ)/2, ⟨0, ?_⟩, ⟨2, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num <;> omega
  · left
    refine ⟨(5*(n:ℤ)+6)/12, ⟨0, ?_⟩, ⟨2, ?_⟩, ⟨7, ?_⟩⟩ <;> norm_num <;> omega
  · right
    refine ⟨(n:ℤ)/2, ⟨0, ?_⟩, ⟨3, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num <;> omega
  · left
    refine ⟨(7*(n:ℤ)+8)/16, ⟨0, ?_⟩, ⟨3, ?_⟩, ⟨10, ?_⟩⟩ <;> norm_num <;> omega
  · right
    refine ⟨(n:ℤ)/2, ⟨0, ?_⟩, ⟨4, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num <;> omega
  · left
    refine ⟨(9*(n:ℤ)+10)/20, ⟨0, ?_⟩, ⟨4, ?_⟩, ⟨13, ?_⟩⟩ <;> norm_num <;> omega
  · right
    refine ⟨(n:ℤ)/2, ⟨0, ?_⟩, ⟨5, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num <;> omega

end PetersenGap.Character

