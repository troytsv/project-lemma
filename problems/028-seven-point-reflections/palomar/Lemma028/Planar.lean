module

public import Lemma028.PlaneSeven

@[expose] public section

/-! A plane is seven points in a small box. The width and height are data,
not assumptions on the input set of integers. -/
namespace ZoneSeven

def cutOutputs (B : Plane) : List (Int × Int) :=
  B.flatMap fun x => B.map fun y =>
    (2*(x.1:Int)-y.1, 2*(x.2:Int)-y.2)

def distinctCount {α : Type} [BEq α] : List α → Nat
  | [] => 0
  | x::xs => if xs.contains x then distinctCount xs else distinctCount xs + 1

abbrev Box := Plane × Nat × Nat

def planeCheck (box : Box) : Bool :=
  let B := box.1
  let w := box.2.1
  let h := box.2.2
  B.length == 7 && h ≤ 20 && B.all (fun p => p.1 ≤ w && p.2 ≤ h) &&
    36 < distinctCount (cutOutputs B) && grid B h w

end ZoneSeven
