import Play
namespace Eight29
open Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Word := Nat → Bool
abbrev Rows := Nat → Nat

def free (x:Nat) : Prop := x<15 ∨ 22≤x
instance {x : Nat} : Decidable (free x) := by unfold free; infer_instance

def gap (d:Nat) : Prop := (1≤d ∧ d≤28) ∨ (51≤d ∧ d≤57)
instance {d : Nat} : Decidable (gap d) := by unfold gap; infer_instance

structure Book where
  T : Rows
  root : Nat

structure Sheet where
  A : Rows
  P : Rows
  S : Rows
  R : Nat
  sol : Nat

def allBelow (p:Nat → Bool) : Nat→Bool
  | 0=>true
  | n+1=>p n && allBelow p n

def digit (row j:Nat) := (row >>> (16*j)) &&& 65535
def row (width A i:Nat) := (A >>> (width*i+16)) &&& ((1<<<width)-1)

def turn (B:Book) (d u:Nat) (b:Bool) :=
  if gap d then digit (B.T d) (2*u+b.toNat) else u

def val (B:Book) (v:Word) : Nat → Nat → Prop
  | 0,u=>u=1
  | n+1,u=>val B v n (turn B (57-n) u (v (57-n)))

def start (B:Book) (t:Nat) : Nat→Nat
  | 0=>B.root
  | i+1=>turn B (i+1) (start B t i) (decide (i+1<t))

def jump (d:Nat) := if 29≤d ∧ d≤50 then 51 else d

def ref3 (w B x y z i:Nat) : Bool :=
  (i < digit B 0) &&
  (let r := row w B i
   x==digit r 0 && y==digit r 1 && z==digit r 2)

def join (B x y z i:Nat) : Bool :=
  if x=0 then y==z
  else if y=0 ∨ x=y then x==z
  else if x=1 ∨ y=1 then z==1
  else ref3 80 B x y z i

def link (B t u w i:Nat) : Bool :=
  if u<2 then u==w else ref3 80 B t u w i

def step (d B v u w i:Nat) : Bool :=
  if u=1 then w==0
  else if d=58 then u==0 && w==1
  else ref3 112 B v u w i

def gate (A B T i:Nat) : Bool :=
  let q := row 80 A i
  let x := digit q 0
  let y := digit q 1
  let z := digit q 2
  join B (digit T (2*x)) (digit T (2*y)) (digit T (2*z)) (digit q 3) &&
  join B (digit T (2*x+1)) (digit T (2*y+1)) (digit T (2*z+1)) (digit q 4)

def pull (U:Nat→Book) (x d A B i:Nat) : Bool :=
  let r := row 80 A i
  let t := digit r 0
  let u := digit r 1
  let w := digit r 2
  link B t (turn (U (x-t)) (d+t) u false) (turn (U x) d w false) (digit r 3) &&
  if gap d then
    link B t (turn (U (x-t)) (d+t) u true) (turn (U x) d w true) (digit r 4)
  else true

def active (x d v:Nat) : Prop := free (x+d) ∧ (d<51 ∨ v.testBit (d-51))
instance {x d v} : Decidable (active x d v) := by unfold active; infer_instance

def remaining (d v:Nat) :=
  v &&& (((1 <<< (d+29-51))-1) ||| (127 <<< (d+51-51)))

def solve (x d A B C T i:Nat) : Bool :=
  let r := row 112 A i
  let v := digit r 0
  let u := digit r 1
  let w := digit r 2
  let p := digit r 3
  let a := digit T (2*u)
  let b := digit T (2*u+1)
  let l := digit T (2*w)
  let h := digit T (2*w+1)
  if active x d v then
    let q := digit r 4
    let m := digit r 5
    let z := digit r 6
    step (d+1) B (remaining d v) a l p &&
    join C b l m z &&
    step (d+1) B v m h q
  else
    a==b && l==h && step (d+1) B v a l p

def layer (U:Nat→Book) (x:Nat) (L:Sheet) (d:Nat) : Bool :=
  let T := (U x).T d
  let A := L.A d
  let B := L.A (jump (d+1))
  let P := L.P d
  let S := L.S d
  allBelow (pull U x d P (L.P (d+1))) (digit P 0) &&
  (if gap d then
    digit T 0==0 && digit T 1==0 && digit T 2==1 && digit T 3==1 &&
    allBelow (gate A B T) (digit A 0) &&
    allBelow (solve x d S (L.S (jump (d+1))) B T) (digit S 0)
  else true)

def rootCheck (U:Nat→Book) (x:Nat) (L:Sheet) (j:Nat) :=
  let t := j+1
  let r := L.R
  let p := digit r (4*j)
  let l := digit r (4*j+1)
  let z := digit r (4*j+2)
  let i := digit r (4*j+3)
  link (L.P 1) t (start (U (x-t)) t t) p l &&
  join (L.A 1) p (digit r (4*t+2)) z i

def header (U:Nat→Book) (x:Nat) (L:Sheet) : Bool :=
  let n := min x 57
  let B := U x
  digit (L.A 58) 0==0 && digit (L.P 58) 0==0 &&
  digit L.R (4*n+2)==0 &&
  step 1 (L.S 1) 127 (digit L.R 2) B.root L.sol &&
  start B 58 (min 57 (414-x))==0 &&
  allBelow (rootCheck U x L) n

def block (U:Nat→Book) (x:Nat) (L:Sheet) (a b:Nat) : Bool :=
  allBelow (fun i=>layer U x L (a+i)) (b-a)

end Eight29
