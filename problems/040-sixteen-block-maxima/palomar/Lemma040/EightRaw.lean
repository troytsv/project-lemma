module

public import Lemma040.EightRule
public import Lemma040.EightClose

@[expose] public section

/- The ordered-block interface is imported unchanged. The pilot used the same
   step interpretation on eight positions. Here the only premise is the root. -/
namespace Eight
set_option autoImplicit false

theorem from_root (root : Proved ⟨9,[]⟩) :
    ¬ ∃ B : Capacity16.Board 27, Capacity16.Cover 8 B := by
  rintro ⟨B, covered⟩
  obtain ⟨a, ha⟩ := board_start B covered
  have stop : Excluded start :=
    root Excluded (fun step prior => advance step prior)
  exact stop.2 a ha

end Eight
