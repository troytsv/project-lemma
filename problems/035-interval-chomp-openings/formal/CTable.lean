namespace Current

def read16 (x i : Nat) := (x >>> (16*i)) &&& 65535
def hop (x : Nat) (b : Bool) (s : Nat) := read16 x (2*s+b.toNat)
def each (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && each p n

theorem fromEach {p : Nat → Bool} {n i : Nat} (check : each p n=true) (u : i<n) : p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each,Bool.and_eq_true] at check
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|h
    · rw [e,check.1]
    exact ih check.2 h

/-- The fields store three 16-bit labels per relation row.
    The last site may have no rows. -/
structure Rows where
  size : Nat
  val : Nat

def Rows.line (r : Rows) (i : Nat) := (r.val >>> (48*i)) &&& 281474976710655
def eq3 (v x y z : Nat) := read16 v 0 == x && read16 v 1 == y && read16 v 2 == z
def sumRel (r : Rows) (k x y z : Nat) : Bool :=
  if k < r.size then eq3 (r.line k) x y z else
    (x==0 && z==y) || ((y==0 || x==y || x==1) && z==x) || (y==1 && z==1)
def sumHop (t : Nat) (l r : Rows) (v j : Nat) (b : Bool) :=
  sumRel (if b then r else l) (hop j b 0)
    (hop t b (read16 v 0)) (hop t b (read16 v 1)) (hop t b (read16 v 2))
def sums (t : Nat) (s l r : Rows) (j : Nat) :=
  each (fun i =>
    let v := s.line i
    let w := (j >>> (32*i)) &&& 4294967295
    sumHop t l r v w false && sumHop t l r v w true) s.size

end Current
