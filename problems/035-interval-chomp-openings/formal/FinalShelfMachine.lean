import CoastPassUniversal
import DuoPassPositive
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


structure PairState where
  s : Nat
  t : Nat
  q : Nat
  h : Nat
  flag : Bool
deriving DecidableEq

def PairState.next (d : PairState) (p q : Joint) : PairState :=
  ⟨stride p q d.s,stride p q d.t,
    (d.q+space p.q+space q.q)%2,(d.h+space p.h+space q.h)%2,
    q.q || (!p.q && d.flag)⟩

def PairState.fin (d : PairState) (p q r : Joint) : Bool :=
  if r.q=false ∧ (q.q=true ∨ p.q=false ∧ d.flag=true) ∧
    (space p.q+space q.q+space r.q)%2=d.q ∧
    (space p.h+space q.h+space r.h)%2=d.h then
      (doneAt p q r Profile.right d.s == 1 || doneAt p q r Profile.right d.t == 1)
  else true

def transitions (L : List PairState) :=
  L.all fun d => glyphs.all fun p => glyphs.all fun q => decide (d.next p q ∈ L)

def terminal (L : List PairState) :=
  L.all fun d => glyphs.all fun p => glyphs.all fun q => glyphs.all fun r => d.fin p q r

def soloStates : List PairState := [
  ⟨130,130,0,0,true⟩,
  ⟨130,130,1,1,true⟩,
  ⟨131,131,0,1,false⟩,
  ⟨131,131,0,1,true⟩,
  ⟨131,131,1,0,false⟩,
  ⟨131,131,1,0,true⟩,
  ⟨142,142,0,0,false⟩,
  ⟨142,142,1,1,false⟩,
  ⟨143,143,0,1,false⟩,
  ⟨143,143,1,0,false⟩,
  ⟨145,145,0,1,false⟩,
  ⟨145,145,0,1,true⟩,
  ⟨145,145,1,0,false⟩,
  ⟨145,145,1,0,true⟩,
  ⟨146,146,0,0,false⟩,
  ⟨146,146,0,0,true⟩,
  ⟨146,146,1,1,false⟩,
  ⟨146,146,1,1,true⟩,
  ⟨203,203,0,1,false⟩,
  ⟨203,203,1,0,false⟩,
  ⟨204,204,0,0,false⟩,
  ⟨204,204,1,1,false⟩,
  ⟨488,488,0,0,true⟩,
  ⟨488,488,1,1,true⟩,
  ⟨497,497,0,0,false⟩,
  ⟨497,497,1,1,false⟩,
  ⟨516,516,0,1,true⟩,
  ⟨516,516,1,0,true⟩,
  ⟨519,519,0,1,false⟩,
  ⟨519,519,1,0,false⟩]

def dualStates : List PairState := [
  ⟨124,0,0,1,true⟩,
  ⟨125,147,0,0,true⟩,
  ⟨429,0,0,1,true⟩,
  ⟨430,0,0,0,false⟩,
  ⟨430,0,0,0,true⟩,
  ⟨430,0,1,1,false⟩,
  ⟨430,0,1,1,true⟩,
  ⟨431,0,1,1,true⟩,
  ⟨432,0,0,1,false⟩,
  ⟨432,0,0,1,true⟩,
  ⟨432,0,1,0,false⟩,
  ⟨432,0,1,0,true⟩,
  ⟨438,476,1,1,true⟩,
  ⟨438,513,0,0,true⟩,
  ⟨444,147,0,0,true⟩,
  ⟨445,513,0,0,false⟩,
  ⟨445,543,1,1,false⟩,
  ⟨446,473,0,1,false⟩,
  ⟨446,544,1,0,false⟩,
  ⟨447,460,1,0,true⟩,
  ⟨447,473,0,1,true⟩,
  ⟨448,0,1,0,false⟩,
  ⟨448,0,1,0,true⟩,
  ⟨448,473,0,1,false⟩,
  ⟨448,473,0,1,true⟩,
  ⟨449,0,1,1,false⟩,
  ⟨449,0,1,1,true⟩,
  ⟨449,513,0,0,false⟩,
  ⟨449,513,0,0,true⟩,
  ⟨450,0,0,0,true⟩,
  ⟨450,476,1,1,true⟩,
  ⟨451,460,1,0,true⟩,
  ⟨452,0,1,1,false⟩,
  ⟨453,0,0,1,true⟩,
  ⟨454,0,0,1,true⟩,
  ⟨454,460,1,0,true⟩,
  ⟨888,0,0,1,false⟩,
  ⟨888,0,0,1,true⟩,
  ⟨890,0,1,1,false⟩,
  ⟨890,0,1,1,true⟩,
  ⟨895,0,1,1,false⟩,
  ⟨932,0,0,1,false⟩,
  ⟨932,544,1,0,false⟩,
  ⟨933,0,0,0,false⟩,
  ⟨933,543,1,1,false⟩,
  ⟨938,0,0,1,true⟩]

theorem soloTransitions : transitions soloStates=true := by decide +kernel
theorem soloTerminal : terminal soloStates=true := by decide +kernel
theorem dualTransitions : transitions dualStates=true := by decide +kernel
theorem dualTerminal : terminal dualStates=true := by decide +kernel

#print axioms dualTerminal

end UpperShelf
end
end Screen.DuoPass.FifthHigh
