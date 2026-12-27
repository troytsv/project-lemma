import TinyNineNarrow
import TinyFiveScan
open Interval.Rotor (Form Fits Matrix span norm stage digit step dfa cap clipped Cropped stage_right stage_next stage_lt norm_end stage_end stage_zero stage_wrap norm_zero stage_tail)
open Interval.Rotor.Scan (pos limit next limit_real next_real row present present_next)
open Interval.Rotor.Verify (every atEvery four at4)

namespace Interval.Crank.Scan
def legal (F : Form) (k b t j z h : Nat) : Prop :=
  (z=0 → live (span F) k j ∧ (k=b → j<t)) ∧
  (0<z → z≤F.c → 0<h) ∧
  min (limit F j z) (b-k + if j<t then 1 else 0) ≤ h ∧ h ≤ limit F j z

variable {F : Form} {a k b t i j : Nat} {H : Nat → Nat}

theorem legal_real (ha : Fits F a) (hc : F.c=9) (ht : t ≤ F.head) (hj : j<a)
    (hole : live a k i) (early : k=b → i<t) (crop : Cropped F a k i b t H) :
    legal F k b t (stage F a j) (pos F i j) (H j-k) := by
  have := F.lower
  have := F.right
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
    rw [stage_live ha hc hj, ←this]
    exact ⟨hole,early⟩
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

variable {B D : Matrix}

theorem follows (ha : Fits F a) (hc : F.c=9) (ht : t ≤ F.head)
    (hole : live a k i) (early : k=b → i<t)
    (ok : Good F a k H) (crop : Cropped F a k i b t H)
    (checked : check F k b t B D = true) (hj : j≤a) :
    ∃ r, present F D (stage F a j) r (eval (dfa F B a) k H j 1) (pos F i j) = true := by
  simp only [check,Bool.and_eq_true] at checked
  induction j with
  | zero =>
    rw [stage_zero ha]
    have hb : pos F i 0 < F.c+1 := by simp only [pos, Nat.zero_le, ↓reduceIte]; omega
    exact ⟨_,atEvery checked.1.1 hb⟩
  | succ j ih =>
    have lt : j<a := by omega
    obtain ⟨r,seen⟩ := ih (by omega)
    simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at seen
    have stepOK := atEvery (atEvery checked.1.2 (stage_lt ha lt)) seen.1.1
    have h := ok.2.2.1 j lt
    have edge := at4 stepOK (show H j-k < 4 by omega)
    have leg := legal_real ha hc ht lt hole early crop
    simp only [jump,seen.1.2,seen.2,leg,↓reduceIte,Bool.and_eq_true] at edge
    rw [eval]
    rcases next_real (i:=i) ha lt with eq|⟨e,eq⟩
    · rw [eq]
      exact ⟨_,present_next edge.1 (stage_next ha lt)⟩
    · have h := edge.2
      rw [ite_eq_left e] at h
      rw [eq]
      exact ⟨_,present_next h (stage_next ha lt)⟩

theorem excludes (ha : Fits F a) (hc : F.c=9) (ht : t ≤ F.head)
    (hole : live a k i) (early : k=b → i<t)
    (ok : Good F a k H) (crop : Cropped F a k i b t H)
    (checked : check F k b t B D = true) :
    eval (dfa F B a) k H a 1 ≠ 1 := by
  obtain ⟨r,h⟩ := follows ha hc ht hole early ok crop checked (Nat.le_refl a)
  rw [stage_end ha] at h
  simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have last := atEvery ((Bool.and_eq_true _ _).mp checked).2 h.1.1
  intro e
  simp only [h.1.2,e,bne_self_eq_false] at last
  contradiction

#print axioms excludes

end Interval.Crank.Scan
