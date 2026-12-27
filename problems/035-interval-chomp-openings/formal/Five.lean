import FiniteRule

namespace Five
open CheckGame

/- Low to high: B at k through k+4, last B, C at s through s+4,
   D at d−4 through d−1, parity of [d,s), and D at s through s+4. -/
def pack (b w c d : Nat) := b + 32*w + 64*c + 2048*d

def odd5 (x : Nat) :=
  (x % 2 + (x/2)%2 + (x/4)%2 + (x/8)%2 + (x/16)%2) % 2 == 1

def immediate (x : Nat) : Bool :=
  let b := x%32
  let c := (x/64)%32
  let w := (x/32)%2
  (b%2 == 1 && odd5 (c%4)) ||
  (odd5 (b%4) && !(odd5 (c%8))) ||
  (w == 0 && !(odd5 b)) ||
  (w == 1 && b%4 == 3 && odd5 b)

def low (k : Nat) := (1 <<< k) - 1
def zone (l h : Nat) := low h - low l

def deletion (x i : Nat) :=
  let y := x - (1 <<< i)
  if i < 5 then y &&& (low (7+i) + zone (11+i) (17+i))
  else if i = 5 then y &&& (low 11 + (1 <<< 20))
  else if i < 11 then y &&& low (10+i)
  else y

def children (x : Nat) := (List.range 21).filterMap
  (fun i => if x.testBit i then some (deletion x i) else none)

def game : Game := ⟨immediate,children⟩

/-- The five children when the three C and six D bits are c and q.
    The D parity bit comes from an originally even interval with one variable point. -/
def child (c q i : Nat) := deletion (pack 31 1 (3+4*c) (15+16*(1-q%2)+32*(q/2))) i

def closed (c q : Nat) :=
  (c%2 == 1 || decide (q<8)) &&
  ((c/2)%2 == 1 || decide (q<16)) &&
  ((c/4)%2 == 1 || decide (q<32))

def small (c q : Nat) :=
  let bit := q%8 == 1 || q%8 == 2 || q%8 == 7
  let exception := q == 11 || q == 13 || q == 14
  (c == 6 && (q == 3 || q == 5 || q == 6)) ||
    (c%2 == 1 && (exception ||
      (bit && (c == 7 || q/8 == 1 || (c == 3 && q/8 == 2)))))

end Five

