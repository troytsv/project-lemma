import LinkTransfer
import EightBound

namespace Design13.Links

/-- For every five-set, at least six outside four-sets require a block meeting that five-set
    for every one of their six completions in the design. -/
theorem six_meeting_rows {X : Type} [Fintype X] [DecidableEq X] (hx : Fintype.card X = 13)
    (D : Finset (Finset X)) (hd : IsFourBlockDesign D) (C : Finset X) (hc : C.card = 5) :
    6 ≤ (meetingRows D C).card := transfer_eight_bound eight_bound hx D hd C hc

#print axioms six_meeting_rows
end Design13.Links
