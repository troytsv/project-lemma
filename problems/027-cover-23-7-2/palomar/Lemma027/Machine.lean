module


@[expose] public section

/- Numeric part only. Each bit in a candidate set is indexed by a 15-bit row. -/
namespace SmallSeven.Machine

def allBits : Nat := (1 <<< 32768) - 1
def tile (i : Nat) : Nat → Nat
  | 0 => (1 <<< (1 <<< i)) - 1
  | n+1 => let a := tile i n; a ||| (a <<< (1 <<< (i+n+1)))
def lane (i : Nat) := tile i (14-i) <<< (1 <<< i)

def row (w i : Nat) := (w >>> (16*i)) &&& 32767
def push (n w p : Nat) := w % (1 <<< (16*n)) ||| (p <<< (16*n))
def stripe : Nat := 0x00010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001

def exch (w m d : Nat) : Nat :=
  let t := (w ^^^ (w >>> d)) &&& m
  w ^^^ t ^^^ (t <<< d)
def swap (n w step : Nat) : Nat :=
  let a := step % 16
  let b := step / 16 % 16
  if a < b then
    if step.testBit 8 then
      if b < n then exch w (32767 <<< (16*a)) (16*(b-a)) else w
    else if b < 15 then exch w (stripe <<< a) (b-a) else w
  else w
def shuffle (n : Nat) : Nat → Nat → Nat → Nat
  | 0,w,_ => w
  | k+1,w,s => if s == 0 then w else shuffle n k (swap n w s) (s >>> 9)

structure Hits where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat

def zero : Hits := ⟨0,0,0,0,0⟩

def add (u : Hits) (s : Nat) : Hits :=
  ⟨u.one ||| s, u.two ||| (u.one &&& s), u.three ||| (u.two &&& s),
    u.four ||| (u.three &&& s), u.five ||| (u.four &&& s)⟩

def hits (m : Nat) : Nat → Hits
  | 0 => zero
  | k+1 => let h := hits m k; if m.testBit k then add h (lane k) else h

def old (w : Nat) (h : Hits) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let p := row w k
    old w h k + (h.two.testBit p).toNat + (h.three.testBit p).toNat + (h.four.testBit p).toNat

def dropMask (u s : Nat) := u ^^^ (u &&& s)

structure Budget where
  legal : Nat
  one : Nat
  two : Nat
  three : Nat
def budgets (n w : Nat) : Nat → Budget
  | 0 => ⟨allBits,0,0,0⟩
  | k+1 =>
    let a := budgets n w k
    let h := hits (row w k) 15
    let used := old w h n
    let bad := if used >= 5 then h.two else if used >= 4 then h.three else h.four
    ⟨dropMask (a.legal &&& h.one) bad, a.one ||| h.two, a.two ||| h.three ||| (a.one &&& h.two),
      a.three ||| (a.two &&& h.two) ||| (a.one &&& h.three)⟩

def ordered (w : Nat) : Nat → Nat
  | 0 => allBits
  | k+1 =>
    let a := ordered w k
    if (w ^^^ (w >>> 1)) &&& (stripe <<< k) == 0 then dropMask a (dropMask (lane (k+1)) (lane k)) else a

def four := dropMask (hits 32767 15).four (hits 32767 15).five
def low (n w : Nat) :=
  let b := budgets n w n
  four &&& (dropMask b.legal b.three) &&& ordered w 14

def edge (n w p s dst : Nat) : Bool :=
  shuffle (n+1) 30 (push n w p) s == dst

def childSet (n w : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (p,x,y)::xs => let z := childSet n w xs; if edge n w p x y then z ||| (1 <<< p) else z

def check (n w : Nat) (xs : List (Nat × Nat × Nat)) : Bool :=
  dropMask (low n w) (childSet n w xs) == 0

end SmallSeven.Machine
