import TinyFiveScan
namespace Interval.Rotor.Start
open Verify Scan
variable {F:Form} {a k b t i j p q r : Nat}
variable {B D : Matrix} {family : Nat → Matrix}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Carry the expected bit only after reaching the opening's column. -/
def flag (F : Form) (a k i j : Nat) : Nat :=
  if k+2=F.last ∧ i+F.delay=a+1 ∧ i<j then 1 else 0

def mark (F : Form) (k j z f : Nat) :=
  if z=0 ∧ k+2=F.last ∧ j+F.delay=span F+1 then 1 else f

def eligible (F : Form) (k j z : Nat) : Prop :=
  z=0 → (k=1 → j+F.c≤span F) ∧ (k=F.last → j+F.delay≤span F)

instance (F:Form) (k j z:Nat) : Decidable (eligible F k j z) := by
  unfold eligible;infer_instance

theorem flags (ha:Fits F a) (_hj:j<a) :
    flag F a k i (j+1)=mark F k (stage F a j) (pos F i j) (flag F a k i j) := by
  have :=F.lower;have :=F.delayBound
  have b:i=j ↔ pos F i j=0:=by
    unfold pos;split <;> omega
  have endPt : stage F a j+F.delay=span F+1 ↔ j+F.delay=a+1 := by
    unfold Fits at ha
    unfold stage span;(repeat' split) <;> omega
  unfold flag mark
  (repeat' split) <;> omega

theorem eligible_real (ha:Fits F a) (_hj:j<a) (hole:k=1 → i+F.c≤a)
    (late:k=F.last → i+F.delay≤a) : eligible F k (stage F a j) (pos F i j) := by
  have :=F.lower;have :=F.right;have :=F.delayBound
  intro u
  have : i=j:=by unfold pos at u;split at u <;> omega
  unfold Fits at ha
  unfold stage span
  (repeat' split) <;> omega

/-- Five 16-bit entries per record: state, attack position, expected bit,
    index of the next record, alternative index when the distance is capped. -/
def entry (F:Form) (D:Matrix) (j r:Nat) := D (norm F j) >>> (16*(1+5*r))

def seen (F:Form) (D:Matrix) (j r u z f:Nat) : Bool :=
  r<digit (D (norm F j)) 0 && digit (entry F D j r) 0 == u &&
    digit (entry F D j r) 1 == z && digit (entry F D j r) 2 == f

def advance (F:Form) (k:Nat) (B D:Matrix) (j r:Nat) : Bool :=
  let e:=entry F D j r
  let z:=digit e 1
  let u:=step B j (digit e 0) (limit F j z)
  let f:=mark F k j z (digit e 2)
  if eligible F k j z then
    seen F D (j+1) (digit (D j) (1+5*r+3)) u (Scan.next F j z) f &&
    (if z=F.c then seen F D (j+1) (digit (D j) (1+5*r+4)) u F.c f else true)
  else true

def ends (F:Form) (D:Matrix) (r:Nat) : Bool :=
  let e:=entry F D (span F) r
  digit e 1 ≤ F.c || ((digit e 0 == 1) == (digit e 2 == 1))

def check (F:Form) (k:Nat) (B D:Matrix) : Bool :=
  every (fun z=>seen F D 0 z 1 z 0) (F.c+1) &&
  every (fun j=>every (advance F k B D j) (digit (D (norm F j)) 0)) (span F) &&
  every (ends F D) (digit (D (norm F (span F))) 0)

theorem seen_next {u z f y : Nat}
    (h : seen F D (j+1) r u z f = true) (eq : norm F y = norm F (j+1)) :
    seen F D y r u z f = true := by
  unfold seen entry;rw [eq];exact h
end Interval.Rotor.Start
