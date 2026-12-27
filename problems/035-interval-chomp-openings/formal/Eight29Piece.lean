import Eight29Core
namespace Eight29
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def part (h:Nat→Bool) (n a b:Nat) :=
  allBelow (fun i => h (a+i)) (min n b - a)

def slice (U:Nat→Book) (x:Nat) (L:Sheet) (d a b:Nat) : Bool :=
  let T := (U x).T d
  let A := L.A d
  let B := L.A (jump (d+1))
  let P := L.P d
  let S := L.S d
  part (pull U x d P (L.P (d+1))) (digit P 0) a b &&
  (if gap d then
    digit T 0==0 && digit T 1==0 && digit T 2==1 && digit T 3==1 &&
    part (gate A B T) (digit A 0) a b &&
    part (solve x d S (L.S (jump (d+1))) B T) (digit S 0) a b
  else true)

def piece (U:Nat→Book) (x:Nat) (L:Sheet) (l r:Nat) :=
  allBelow (fun j =>
    let d := l/65536+j
    slice U x L d (l-65536*d) (r-65536*d)) ((r+65535)/65536-l/65536)

end Eight29
