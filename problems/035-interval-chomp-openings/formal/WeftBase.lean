import WeftSpec
import LeanSweep
namespace Interval.Rotor.Weft
open Verify
set_option maxHeartbeats 1400000
abbrev coord := model 22
abbrev Rect (α : Type) := Nat → Nat → α

/-- All six forward caps see only the ends.  In the interior column 5
    has every relevant comparison of the actual column. -/
def spot (r j : Nat) := if r≤6 then 14-r else j
def phase (a i : Nat) := spot (a-i) (min 5 i)
def prev (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => phase a i+1

def entry (k q : Nat) (A T : Matrix) (R : Rect Space) (J : Rect Hop) (r j : Nat) : Prop :=
  gate coord k q (spot r j) (A r) (T r) (R r j)
    (R (r-1) (min 5 (j+1))) (J r j) = true

structure Check (k q : Nat) (A T : Matrix) (d p : Nat)
    (R : Rect Space) (J : Rect Hop) : Prop where
  root : ∀ a, Range k a → validM coord 0 (R a 0) 0 (seed d a) (seed p a) (fun _ => 1) = true
  edges : ∀ r j, Cell k r j → entry k q A T R J r j

def verified (k q : Nat) (A T : Matrix) (d p : Nat) : Prop :=
  ∃ R J, Check k q A T d p R J

def place {α : Type} (M : Rect α) (a i : Nat) := M (a-i) (min 5 i)
def point (a i : Nat) := norm coord (prev a i)
def mainAt (a : Nat) (R : Rect Space) : MainRel := fun i d p f =>
  ∃ b, validM coord (point a i) (place R a i) b d p f = true
def subAt (a : Nat) (R : Rect Space) : SubRel := fun i d s w e =>
  ∃ b, validS coord (point a i) (place R a i) b d s w e = true

variable {a i k q h : Nat}

theorem prev_lt (hi : i<a) : prev a i < span coord := by
  change prev a i<14
  cases i with
  | zero => rw [prev];omega
  | succ i => rw [prev];unfold phase spot;split <;> omega

theorem point_end (lo : Size a) : point a a = span coord := by
  obtain ⟨l,u,e⟩:=lo
  cases a with
  | zero => omega
  | succ a =>
    change norm coord (prev (a+1) (a+1))=14
    rw [prev];unfold phase spot
    rw [show a+1-a=1 by omega]
    rfl

theorem right (hi : i<a) {w : Nat} (hw : w≤5) :
    a≤i+w ↔ span coord ≤ phase a i + w := by
  change _ ↔ 14 ≤ _
  unfold phase spot;split <;> omega

theorem wrap (lo : Size a) (hi : i<a) : 5-i=5-phase a i := by
  unfold phase spot
  obtain ⟨l,u,e⟩:=lo
  split <;> omega

theorem alive_iff (hi : i<a) :
    alive coord k q (phase a i) h = true ↔ q < k+h ∧ (q=1 → i+6≤a) := by
  have := right hi (w:=5) (by omega)
  change (a≤i+5 ↔ 14≤phase a i+5) at this
  change decide (q<k+h ∧ (q=1 → phase a i+6≤14))=true ↔ _
  rw [decide_eq_true_eq];omega

theorem edges {A T : Matrix} {d p : Nat} {R : Rect Space} {J : Rect Hop}
    (cert : Check k q A T d p R J) (ha : Range k a) (i : Nat) (hi : i<a) :
    gate coord k q (phase a i) (A (a-i)) (T (a-i))
      (place R a i) (place R a (i+1)) (place J a i) = true := by
  have h:= cert.edges _ _ (cell ha hi)
  unfold entry at h
  rw [show min 5 (min 5 i+1) = min 5 (i+1) by omega,
    show a-i-1 = a-(i+1) by omega] at h
  exact h

#print axioms edges
end Interval.Rotor.Weft

