import FanFifthMeter
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

def spr : Joint := ⟨false,true,false,true⟩
def runN : Clock := ⟨[(80,0,0),(81,1,0),(86,1,1),(98,1,1),(100,0,1),(101,1,0),
    (110,0,1),(111,0,0),(112,0,0),(113,0,0),(119,0,1),(371,0,1)],
  [spr,first,⟨true,true,false,false⟩],[(first,spr),(spr,spr)],false⟩
def runM : Clock := ⟨[(132,0,0),(520,1,0),(521,1,0),(522,0,0)],
  [spr,first],[(first,spr),(spr,spr)],false⟩
theorem goodN : runN.valid=true := by decide +kernel
theorem goodM : runM.valid=true := by decide +kernel

def banner (o : Bool) (n t : Bool) :=
  openAt ⟨false,o,false,true⟩ ⟨!o,!o,false,n⟩ ⟨true,true,false,t⟩ 6

theorem sprHead (o n t : Bool) (l : n=true ∨ t=true) :
    (banner o n t,o.toNat,n.toNat*t.toNat)∈runN.states := by
  cases o <;> cases n <;> cases t <;> first | decide +kernel | contradiction | simp at l

theorem sprLast : (openAt ⟨false,true,false,false⟩ behindH ⟨false,false,false,true⟩ 6,0,0)
    ∈runM.states := by decide +kernel

theorem sprDots {g : Nat → Joint} (n : Nat) (l : 1≤n)
    (h : ∀ i, 5≤i → i≤3+2*n → g i=first)
    (f : g 1=spr) (d : g 2=spr) (u : g 3=first) (v : g 4=spr) :
    CrestRead.inside g right n 66=1 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      rw [CrestRead.inside,CrestRead.inside,h 5 (by omega) (by omega),v,u,d,f]
      decide +kernel
    | succ n ih =>
      rw [CrestRead.inside,h _ (by omega) (by omega),h _ (by omega) (by omega),
        show stride first first 66=66 by decide +kernel]
      exact ih (by omega) (fun _ a b=>h _ a (by omega))

#print axioms goodN

end
end Screen.DuoPass.FanFifth
