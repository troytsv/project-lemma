module

public import Dihedral014.Mask014
public import Dihedral014.NormalizedModel

@[expose] public section

namespace Normalized014

inductive Axis where
  | fixed (v : Nat)
  | head (i : Nat)
  | tail (i : Nat)
deriving DecidableEq, Repr

def atoms : List (Nat × Axis) :=
  [(0,.fixed 0),(0,.fixed 1),(1,.fixed 0),
   (2,.head 0),(3,.head 1),(4,.head 2),(5,.head 3),
   (6,.tail 0),(7,.tail 1),(8,.tail 2),(9,.tail 3),(10,.tail 4)]

def value (h k : Nat) : Axis → Nat
  | .fixed v => v
  | .head i => digit h i
  | .tail i => digit k i

def point (h k : Nat) (a : Nat × Axis) := a.1 + 11 * value h k a.2
def full : Nat := maskOnes 161051
def unite : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| unite xs

theorem unite_bit {x k : Nat} {xs : List Nat} (hx : x ∈ xs) (hk : x.testBit k = true) :
    (unite xs).testBit k = true := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · simp [unite,hk]
    · simp [unite,ih h]

def paired (i j z : Nat) :=
  unite ((List.range 11).map (fun v => digitStripe i ((z+v)%11) &&& digitStripe j v))

def pairMask (h z : Nat) : Axis → Axis → Nat
  | .tail i, .tail j => paired i j z
  | .tail i, b => memo (digitStripe i) ((z + value h 0 b)%11)
  | a, .tail j => memo (digitStripe j) ((value h 0 a + 11 - z)%11)
  | a, b => if (value h 0 a + 11 - value h 0 b)%11 = z then full else 0

def pairs (s : Nat) := (atoms.flatMap (fun a => atoms.map (fun b => (a,b)))).filter
  (fun ab => (ab.1.1 + 11 - ab.2.1) % 11 == s)

def isTail : Axis → Bool | .tail _ => true | _ => false
abbrev Pair := (Nat × Axis) × (Nat × Axis)
def offset (t : Nat) (ab : Pair) := (t/11 + (if ab.1.1 < ab.2.1 then 1 else 0)) % 11
def fixedPairs (s : Nat) := (pairs s).filter (fun ab => !isTail ab.1.2 && !isTail ab.2.2)
def tailPairs (s : Nat) := (pairs s).filter (fun ab => isTail ab.1.2 && isTail ab.2.2)
def mixedPairs (s : Nat) := (pairs s).filter (fun ab => isTail ab.1.2 != isTail ab.2.2)
def hit (h t : Nat) (ab : Pair) :=
  (value h 0 ab.1.2 + 11 - value h 0 ab.2.2) % 11 == offset t ab
def direct (h t : Nat) := (fixedPairs (t%11)).any (hit h t)
def bothMask (t : Nat) := unite ((tailPairs (t%11)).map (fun ab =>
  pairMask 0 (offset t ab) ab.1.2 ab.2.2))
def mixedMask (h t : Nat) := unite ((mixedPairs (t%11)).map (fun ab =>
  pairMask h (offset t ab) ab.1.2 ab.2.2))
def row (h t : Nat) := if direct h t then full else bothMask t ||| mixedMask h t

def targets := (List.range 55).map (fun u => (u/11+1)+11*(u%11))

def kill (h : Nat) : List Nat → Nat → Bool
  | [], live => live == 0
  | t :: ts, live => if live == 0 then true else kill h ts (live &&& row h t)

def check (h : Nat) := kill h targets full

theorem kill_sound {h k : Nat} (ts : List Nat) (live : Nat) (hl : live.testBit k = true)
    (hs : ∀ t ∈ ts, (row h t).testBit k = true) : kill h ts live = false := by
  have hn : live ≠ 0 := by rintro rfl; simp at hl
  induction ts generalizing live with
  | nil => simp [kill,hn]
  | cons t ts ih =>
    simp only [kill, beq_iff_eq, hn, ↓reduceIte]
    apply ih
    · simp [Nat.testBit_and,hl,hs _ (List.mem_cons_self ..)]
    · exact fun z hz => hs z (List.mem_cons_of_mem t hz)
    · intro he
      have ht := hs t (List.mem_cons_self ..)
      have : (live &&& row h t).testBit k = true := by simp [hl,ht]
      simp [he] at this

end Normalized014
