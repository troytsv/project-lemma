import Planar

/-! The score-38 residual test, using the same unbounded masks as Seven.
The second sign translates by the actual height of the box. -/
namespace CapGrid
open ZoneSeven

def keep (xs : List Nat) : Bool :=
  let m := xs.foldl max 0
  score m xs != 38 || mask xs % 63 != 7 || prog m xs ||
    xs.any fun x => score m (xs.erase x) ≤ 30

def direction (B : Plane) (h r s : Nat) : Bool :=
  if Nat.gcd r s != 1 then true else
    keep (labels B r s) &&
    (r == 0 || s == 0 || keep (B.map fun p => r*p.1 + s*(h-p.2)))

def check (box : Box) : Bool :=
  let B := box.1
  let w := box.2.1
  let h := box.2.2
  B.length == 7 && B.all (fun p => p.1 ≤ w && p.2 ≤ h) &&
    38 < distinctCount (cutOutputs B) &&
    (List.range (3*h+1)).all fun r => (List.range (3*w+1)).all fun s => direction B h r s
end CapGrid
