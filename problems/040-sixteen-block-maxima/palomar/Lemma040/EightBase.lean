module

public import Lemma040.Sound
public import Lemma040.Rename

@[expose] public section

/-! Kernel-facing types. A position is only a tag and a list of distinct paid masks. -/
namespace Eight
open Column
set_option autoImplicit false

structure Pos where
  tag : Nat
  paid : List Nat
  deriving DecidableEq, Repr

structure Fee where
  c : Nat
  u : Nat
  q : List Nat

def vec (f : Nat → Nat) := (List.range 16).map f
def bitrow (x : Nat) := vec (fun j => if x.testBit j then 1 else 0)
def occ (F : List Nat) (j : Nat) := (F.filter (fun x => x.testBit j)).length
def lows (F : List Nat) := (F.filter (fun x => count x == 4)).length
def allLow (F : List Nat) := F.all (fun x => count x == 4)
def left (s : Pos) := 27 - s.paid.length
def rems (s : Pos) := vec (fun j => 8 - occ s.paid j)
def full (s : Pos) := vec (fun j => if s.tag % 10 ≤ occ s.paid j then 1 else 0)
def dot (q r : List Nat) :=
  ((List.range 16).map fun j => q[j]?.getD 0 * r[j]?.getD 0).sum

def shape (s : Pos) (f : Fee) : Bool :=
  decide (s.tag ≤ 18) && decide (0 < left s) && decide s.paid.Nodup &&
  s.paid.all (fun y => decide (y < 2^16) && decide (4 ≤ count y)) &&
  (if s.tag == 9 then allLow s.paid && s.paid.all (fun y => y.testBit 0)
   else (f.q.length == 16) && decide (f.q.sum < half) &&
        decide (f.c * 16 + f.u ≤ half) &&
        decide (dot f.q (rems s) < f.c * (rems s).sum + f.u * left s))

def cheap (f : Fee) (x : Nat) : Prop := cost f.q x < f.c * count x + f.u

def Fit (s : Pos) (x : Nat) : Prop :=
  ∀ y ∈ s.paid, intersects x y ∧ cost (bitrow y) x + left s ≤ cost (rems s) y + 1

def NextLow (s : Pos) (x : Nat) : Prop :=
  count x = 4 ∧ allLow s.paid = true ∧ left s + 3 ≤ cost (rems s) x ∧
  (if s.tag = 9 then x.testBit 0 = true else cost (full s) x = 0)

def Need (s : Pos) (f : Fee) (x : Nat) : Prop :=
  x < 2^16 ∧ ((s.tag = 9 ∧ x = 0) ∨
    (Fit s x ∧ ((NextLow s x ∧ (10 ≤ s.tag → cheap f x)) ∨
     (s.tag ≠ 9 ∧ 5 ≤ count x ∧ count x ≤ 16 ∧ cheap f x ∧
      (s.tag < 10 → count x + 5 * (left s - 1) ≤ (rems s).sum)))))

/-- If an actual high is taken, it is taken only after all lows are paid. -/
def Target (s : Pos) (x p : Nat) (t : Pos) : Prop :=
  Cov.Rename.image p (2^16 - 1) = 2^16 - 1 ∧
  (∀ z ∈ t.paid, z ∈ ((x :: s.paid).map (Cov.Rename.image p))) ∧
  (if s.tag = 9 then
    if x = 0 then t.tag ≠ 9 ∧ t.tag % 10 = s.paid.length
    else t.tag = 9 ∧ Cov.Rename.slot p 0 = 0
   else t.tag ≠ 9 ∧ t.tag % 10 = s.tag % 10) ∧
  (allLow t.paid ≠ true → 5 ≤ count x ∧ lows t.paid = lows s.paid)
end Eight
