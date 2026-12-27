import TinyFiveLocal
import TinyFiveNarrow

namespace Interval.Rotor.Scan
open Verify

/-- Before the attack this records the distance to its column, capped at c.
    Afterwards the index stores c+1 plus the number of wrapping columns. -/
def pos (F : Form) (i j : Nat) : Nat :=
  if j ≤ i then min F.c (i-j) else F.c+1+(F.c-1-i)

def limit (F : Form) (j z : Nat) : Nat :=
  if z=0 then 0
  else if z≤F.c then (if z=F.c then 2 else 3)
  else if span F ≤ j+(z-(F.c+1)) then 2 else 1

def next (F : Form) (j z : Nat) : Nat :=
  if z=0 then F.c+1+(F.c-1-j)
  else if z≤F.c then z-1 else z

def legal (F : Form) (k b t j z h : Nat) : Prop :=
  (z=0 → (k=1 → j+F.c≤span F) ∧ (k=b → j<t)) ∧
  (0<z → z≤F.c → 0<h) ∧
  min (limit F j z) (b-k + if j<t then 1 else 0) ≤ h ∧ h ≤ limit F j z

variable {F : Form} {a k b t i j : Nat} {H : Nat → Nat}

theorem limit_real (ha : Fits F a) (hj : j<a) :
    limit F (stage F a j) (pos F i j) = cap F a i j := by
  have := F.lower
  have := F.right
  have wr := stage_right ha hj (w:=F.c-1-i) (by omega)
  unfold limit pos cap
  by_cases u : j≤i
  · rw [ite_eq_left u]
    (repeat' split) <;> omega
  · rw [ite_eq_right u]
    (repeat' split) <;> omega

theorem next_real (ha : Fits F a) (hj : j<a) :
    pos F i (j+1) = next F (stage F a j) (pos F i j) ∨
     pos F i j = F.c ∧ pos F i (j+1) = F.c := by
  have := F.lower
  have := stage_wrap ha hj
  unfold next pos
  (repeat' split) <;> omega

theorem legal_real (ha : Fits F a) (ht : t ≤ F.head) (hj : j<a)
    (hole : k=1 → i+F.c≤a) (early : k=b → i<t) (crop : Cropped F a k i b t H) :
    legal F k b t (stage F a j) (pos F i j) (H j-k) := by
  have := F.lower
  have := F.right
  have endCol := stage_right ha hj (w:=F.c-1) (by omega)
  have startCol : stage F a j<t ↔ j<t := by
    unfold Fits at ha
    unfold stage span
    (repeat' split) <;> omega
  unfold legal
  simp only [limit_real ha hj, startCol]
  obtain ⟨lo,top⟩ := crop j hj
  refine ⟨?_,?_,top⟩
  · intro h
    have : i=j := by unfold pos at h; split at h <;> omega
    constructor <;> omega
  · intro l u
    apply lo
    unfold pos at l u
    by_cases h : j≤i
    · rw [ite_eq_left h] at l
      omega
    · rw [ite_eq_right h] at u
      omega

instance (F : Form) (k b t j z h : Nat) : Decidable (legal F k b t j z h) := by
  unfold legal
  infer_instance

/-- Ten digits per record: classifier state, attack index, and two destinations
    for each of the four possible heights. -/
def row (F : Form) (D : Matrix) (j r : Nat) := D (norm F j) >>> (16*(1+10*r))

def present (F : Form) (D : Matrix) (j r u z : Nat) : Bool :=
  r < digit (D (norm F j)) 0 && digit (row F D j r) 0 == u && digit (row F D j r) 1 == z

def jump (F : Form) (k b t : Nat) (B D : Matrix) (j r h : Nat) : Bool :=
  let s := row F D j r
  let z := digit s 1
  let u := step B j (digit s 0) h
  let d := digit (D j) (1+10*r+2+2*h)
  let e := digit (D j) (1+10*r+3+2*h)
  if legal F k b t j z h then
    present F D (j+1) d u (next F j z) &&
    (if z=F.c then present F D (j+1) e u F.c else true)
  else true

def check (F : Form) (k b t : Nat) (B D : Matrix) : Bool :=
  every (fun z => present F D 0 z 1 z) (F.c+1) &&
  every (fun j => every (fun r => four (jump F k b t B D j r)) (digit (D (norm F j)) 0)) (span F) &&
  every (fun r => digit (row F D (span F) r) 0 != 1) (digit (D (norm F (span F))) 0)

theorem present_next {D : Matrix} {u z j r : Nat}
    (h : present F D (j+1) r u z = true) {y : Nat} (eq : norm F y = norm F (j+1)) :
    present F D y r u z = true := by
  unfold present row
  rw [eq]
  exact h

end Interval.Rotor.Scan
