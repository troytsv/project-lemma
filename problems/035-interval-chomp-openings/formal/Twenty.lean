import TwentyLastReefClose

namespace Twenty
open Interval JournalSix

theorem silent : Silent 20 6 (Physical.Board 20 6) 249 :=
  EvenG.LastFront.Reef.cutAt (a:=20) (c:=6) (by decide) (by decide) rfl

theorem low : Onset.low 6 20 :=
  EvenG.LastFront.Reef.low (c:=6) (by decide) (by decide)

theorem outcome : Wins 20 6 .B (S 20 6) ∧ ¬∃ x, Physical.start 20 6 x :=
  EvenG.LastFront.Reef.loses (by decide) (by decide) rfl

#print axioms silent
#print axioms low
#print axioms outcome
end Twenty
