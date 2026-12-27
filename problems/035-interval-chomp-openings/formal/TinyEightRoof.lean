import TinyEightRoofSeedsFirst
import TinyEightRoofSeedsLater
import TinyEightRoofSpecial
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t r e h s : Nat} {P Q:Board}

def ledger (g y:Nat) :=
  if g=3 then if y=1 then First.p1 else if y=3 then First.p3 else First.p5
  else if y=1 then Later.p1 else if y=3 then Later.p3 else Later.p5

def low (g y i t:Nat) := (ledger g y).testBit (128*t+i)
def fire (a g y:Nat) (P:Board) := low g y (window a y P) (tick a g y P)

theorem short (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (c:Basic a g)
    (front:Front a 8 allPts 0 P) (full:∀ x,x<2*a-g→P x) (alive:∀ i,7≤i→i<a-(2*g-3)→P (2*a+i))
    (l:y=1 ∨ y=3 ∨ y=5) :
    goodAt a 8 (Regular.mark a g) P (a+y) ↔ fire a g y P := by
  have b:Start a g y P:=⟨lo,hg,l,front,full,alive⟩
  rcases hg with h|h
  · subst g
    rcases l with rfl|rfl|rfl
    · exact play o (.inl rfl) c First.check First.ready1 b
    · exact play o (.inl rfl) c First.check First.ready3 b
    exact play o (.inl rfl) c First.check First.ready5 b
  subst g
  rcases l with rfl|rfl|rfl
  · exact play o (.inr rfl) c Later.check Later.ready1 b
  · exact play o (.inr rfl) c Later.check Later.ready3 b
  exact play o (.inr rfl) c Later.check Later.ready5 b
#print axioms short
end
end Interval.Eight.Roof
