module

public import Petersen016.Proof.CharacterColour
public import Petersen016.Proof.CharacterTransfer

@[expose] public section

namespace PetersenGap.Character

/-- One of the two middle-third tests suffices for three labels on the physical graph. -/
theorem from_character {n k : ℕ} (hk : 0<k) (hn : 2*k<n) (hc : Outer n k ∨ Inner n k) :
    HasGapLabeling (petersen n k) 3 := by
  have N : 0<n := by omega
  rcases hc with ⟨q,h1,hkq,h3⟩|⟨q,h1,hkq,h3⟩
  · obtain ⟨l,hl,_⟩ := outer_transfer hk hn (shade n q) (shade_period N q)
      (shade_jump (d:=1) N q (by simpa using h1)) (shade_jump N q hkq)
      (shade_jump (d:=3*k) N q (by simpa using h3))
    exact ⟨l,hl⟩
  · obtain ⟨l,hl,_⟩ := inner_transfer hk hn (shade n q) (shade_period N q)
      (shade_jump (d:=1) N q (by simpa using h1)) (shade_jump N q hkq)
      (shade_jump (d:=3) N q (by simpa using h3))
    exact ⟨l,hl⟩

end PetersenGap.Character

