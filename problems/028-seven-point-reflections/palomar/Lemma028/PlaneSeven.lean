module


@[expose] public section

namespace ZoneSeven

abbrev Plane := List (Nat × Nat)
def labels (B : Plane) (r s : Nat) : List Nat :=
  B.map fun p => r*p.1 + s*p.2

def mask : List Nat → Nat
  | [] => 0
  | y::ys => (1 <<< (6*y)) ||| mask ys

def flipMask (m : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => (1 <<< (6*(m-y))) ||| flipMask m ys

def spread (m : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (m <<< (12*x)) ||| spread m xs

def score (m : Nat) (xs : List Nat) := spread (flipMask m xs) xs % 63

def prog (m : Nat) (xs : List Nat) : Bool :=
  let a := flipMask m xs
  let b := mask xs <<< (6*m)
  xs.any fun x => ((a <<< (12*x)) &&& b) != (1 <<< (6*(x+m)))

def eqModel (xs : List Nat) : Bool :=
  let lo := xs.foldl min 256
  let ys := xs.map (· - lo)
  let ms := mask ys
  ms == mask [0,1,3,4,9,10,12] || ms == mask [0,1,3,7,9,10,12] ||
    ms == mask [0,2,3,8,9,11,12] || ms == mask [0,2,3,5,9,11,12]

def leaf (xs : List Nat) : Bool :=
  let m := xs.foldl max 0
  let s := score m xs
  s > 36 || mask xs % 63 != 7 || prog m xs ||
   (if s ≤ 33 then eqModel xs else xs.any fun x => score m (xs.erase x) + 7 ≤ s)

def atSlope (B : Plane) (r s : Nat) : Bool :=
  if Nat.gcd r s != 1 then true else
    leaf (labels B r s) &&
    (r == 0 || s == 0 || leaf (B.map fun p => r*p.1 + s*(20-p.2)))

def grid (B : Plane) (h w : Nat) : Bool :=
  (List.range (3*h+1)).all fun r => (List.range (3*w+1)).all fun s => atSlope B r s
end ZoneSeven
