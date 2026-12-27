import FanFifthOdd
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

structure Mark where
  base : Joint
  extras : List Joint
  bottom : List (Joint × Joint × Joint)
  finish : List (Joint × Joint × Joint)
  free : List Nat
  wait : List Nat
  tip : Tip
def Mark.valid (t : Mark) : Bool :=
  (t.free.all fun s=>decide (stride t.base t.base s ∈ t.free) &&
    (t.bottom.all fun p=>decide (doneAt p.1 p.2.1 p.2.2 t.tip s=1))) &&
  (t.wait.all fun s=>decide (stride t.base t.base s ∈ t.wait) &&
    (t.extras.all fun g=>decide (stride g t.base s ∈ t.free ∧ stride t.base g s ∈ t.free)) &&
    (t.finish.all fun p=>decide (doneAt p.1 p.2.1 p.2.2 t.tip s=1)))
theorem Mark.read {t : Mark} {f : Nat → Joint} (ok : t.valid=true)
    (n j s : Nat) (h : s∈if j≤3+2*n then t.wait else t.free)
    (b : ∀ z, 4≤z → z≤3+2*n → if z=j then f z ∈ t.extras else f z=t.base)
    (p : (f 3,f 2,f 1) ∈ if j≤3 then t.finish else t.bottom) :
    CrestRead.inside f t.tip n s=1 := by
  obtain ⟨free,wait⟩:=Bool.and_eq_true_iff.mp ok
  induction n generalizing s with
  | zero =>
    rw [CrestRead.inside]
    by_cases e:j≤3
    · rw [ite_eq_left e] at h p
      have r:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wait _ h)).2 _ p
      exact of_decide_eq_true r
    rw [ite_eq_right e] at h p
    have r:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp free _ h)).2 _ p
    exact of_decide_eq_true r
  | succ n ih =>
    rw [CrestRead.inside]
    refine ih _ ?_ fun z a b'=>b _ a (by omega)
    have u:=b (3+2*n+2) (by omega) (by omega)
    have v:=b (3+2*n+1) (by omega) (by omega)
    by_cases e:j≤3+2*(n+1)
    · rw [ite_eq_left e] at h
      obtain ⟨w,d⟩:=Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wait _ h)).1
      split at u <;> split at v
      · omega
      · rw [v,ite_eq_right (by omega : ¬j≤3+2*n)]
        exact (of_decide_eq_true (List.all_eq_true.mp d _ u)).1
      · rw [u,ite_eq_right (by omega : ¬j≤3+2*n)]
        exact (of_decide_eq_true (List.all_eq_true.mp d _ v)).2
      rw [u,v,ite_eq_left (by omega : j≤3+2*n)]
      exact of_decide_eq_true w
    rw [ite_eq_right e] at h
    rw [ite_eq_right (by omega : 3+2*n+2≠j)] at u
    rw [ite_eq_right (by omega : 3+2*n+1≠j)] at v
    rw [u,v,ite_eq_right (by omega : ¬j≤3+2*n)]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp free _ h)).1

def closedJ : Joint:=⟨true,true,false,false⟩
def markV : Mark:=⟨solid,[behindH,first],[(behindH,solid,behindH)],
  [(behindH,behindH,behindH)],[140,147,430],[124,432],right⟩
def markD : Mark:=⟨first,[closedJ],[(Profile.pair,first,Profile.pair)],[],[81],[60,86],right⟩
theorem marks : markV.valid=true ∧ markD.valid=true := by decide +kernel
#print axioms Mark.read
#print axioms marks
end
end Screen.DuoPass.FanFifth
