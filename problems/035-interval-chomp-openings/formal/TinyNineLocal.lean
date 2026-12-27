import TinyFiveLocal
import TinyNineSpec
namespace Interval.Crank
open Interval.Rotor (Form Fits Matrix span norm stage digit step dfa cap clipped Cropped stage_right stage_next stage_lt norm_end stage_end stage_zero stage_wrap norm_zero stage_tail)

theorem stage_live {a q i : Nat} {F : Form} (ha : Fits F a) (hc : F.c=9) (hi : i<a) :
    live (span F) q (stage F a i) ↔ live a q i := by
  have := F.left
  have := F.right
  have edge := stage_right ha hi (w:=1) (by omega)
  have front : 7≤stage F a i ↔ 7≤i := by
    unfold Fits at ha
    unfold stage span
    (repeat' split) <;> omega
  unfold live
  omega

namespace Verify
open Interval.Rotor.Verify (Space Hop mrow srow register trans validM validS four at4 every atEvery feed useS subcheck)
def alive (F : Form) (k q j h : Nat) : Bool :=
  decide (q < k+h ∧ live (span F) q j)

def useM (F : Form) (k q j A T : Nat) (D : Space) (z x y h : Nat) : Bool :=
  let d := trans A (digit z 0) h
  let p := trans A (digit z 1) h
  let b := digit x h
  let s := trans T (register z (F.c-1)) (q - min k q)
  let e := if alive F k q j h then
             (if j+1 = span F then (if s = 1 then 0 else d)
              else if b = 0 then 0 else digit (mrow F D (b-1)) 0)
           else d
  (if alive F k q j h then validS F (norm F (j+1)) D (digit y h) d s (F.c-1-j) e else true) &&
  ((e == 0 && p == 0) || validM F (norm F (j+1)) D (b-1) e p (feed T k q h (register z)))

def maincheck (F : Form) (k q j A T : Nat) (R D : Space) (J : Hop) (i : Nat) :=
  let z := mrow F R i
  let x := (J.mm >>> (64*i)) &&& (2^64-1)
  let y := (J.ms >>> (64*i)) &&& (2^64-1)
  four (useM F k q j A T D z x y)

def gate (F : Form) (k q j A T : Nat) (R D : Space) (J : Hop) : Bool :=
  four (fun h => trans A 0 h == 0 && trans T 0 h == 0) &&
  every (subcheck F k q j A T R D J) R.ns &&
  every (maincheck F k q j A T R D J) R.nm

def node (F : Form) (k q : Nat) (A T : Matrix) (R : Nat → Space) (J : Nat → Hop) (j : Nat) : Prop :=
  gate F k q j (A j) (T j) (R (norm F j)) (R (norm F (j+1))) (J j) = true

structure Pass (F : Form) (k q : Nat) (A T : Matrix) (d p : Nat)
    (R : Nat → Space) (J : Nat → Hop) : Prop where
  root : validM F 0 (R 0) 0 d p (fun _ => 1) = true
  ok : ∀ j, j < span F → node F k q A T R J j

def Done (F : Form) (k q : Nat) (A T : Matrix) (d p : Nat) : Prop :=
  ∃ R J, Pass F k q A T d p R J


theorem stitch {p : Nat → Bool} {start n : Nat}
    (left : every p start = true)
    (right : every (fun i => p (start+i)) n = true) : every p (start+n) = true := by
  induction n with
  | zero => exact left
  | succ n ih =>
    rw [every,Bool.and_eq_true] at right
    rw [Nat.add_succ,every,Bool.and_eq_true]
    exact ⟨right.1,ih right.2⟩

#print axioms stage_live
#print axioms stitch
end Verify
end Interval.Crank
