import TinyEightJetSpec
namespace Interval.Eight.Frost

noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

def mask (g y:Nat) : Nat :=
  if g=3 then
    if y=2 then 0x6996966900000000 else if y=4 then 0x6900000000006900006900696900 else 0
  else if y=2 then 0x100000004000006986966904104004 else if y=4 then 0x20004920492020004900004920494920 else 0

def fire (a g:Nat) (P:Board) (y:Nat) : Prop :=
  (mask g y).testBit (Jet.digits P (2*a-7+y) 7)
end
end Interval.Eight.Frost
namespace Interval.Eight
abbrev Head.before (a:Nat) := Frost.fire a 3
abbrev Next.before (a:Nat) := Frost.fire a 4
end Interval.Eight
