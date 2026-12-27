import DuoPassJProtect
import CoastPassShiftPlay
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

open Screen.DuoPass.Y.Jump
namespace Shift

def phase (i j z : Nat) (p : Joint) := if z<i then 730 else signal j z p

theorem reject (f : Nat → Joint) (i j : Nat) (ii : 4≤i) (ee : i%2=0) (ij : i<j) (o : j%2=1)
    (b : f 1=behindH) (c : f i=solid) (r : Nat)
    (w : ∀ y, 2≤y → y≤3+2*r → f y=solid ∨ f y=behindH)
    (h : ∀ y, j≤y → y≤3+2*r → (f y=solid ↔ y≠j))
    (d : ∀ y, 2≤y → y<j → ((y<i ∧ y%2=0) ∨ (i<y ∧ y%2=1)) → y<3+2*r → f y=f (y+1)) :
    CrestRead.inside f ⟨true,true,true⟩ r (phase i j (3+2*r) (f (3+2*r)))≠1 := by
  induction r with
  | zero =>
    rw [CrestRead.inside,b,phase,ite_eq_left (by omega),←d 2 (by omega) (by omega) (by omega) (by omega)]
    rcases w 2 (by omega) (by omega) with g|g <;> rw [g] <;> decide +kernel
  | succ r ih =>
    let x:=3+2*r
    have z : x=3+2*r := rfl
    rw [CrestRead.inside]
    change CrestRead.inside f ⟨true,true,true⟩ r
      (stride (f (x+2)) (f (x+1)) (phase i j (x+2) (f (x+2)))) ≠ 1
    have step : stride (f (x+2)) (f (x+1)) (phase i j (x+2) (f (x+2))) =
        phase i j x (f x) := by
      unfold phase
      by_cases p : x<i
      · rw [ite_eq_left p]
        by_cases q : x+2<i
        · rw [ite_eq_left q,←d (x+1) (by omega) (by omega) (by omega) (by omega)]
          rcases w (x+1) (by omega) (by omega) with g|g <;> rw [g] <;> decide +kernel
        rw [ite_eq_right q,show f (x+1)=solid from (by rw [show x+1=i by omega,c])]
        unfold signal
        by_cases t : j≤x+2
        · rw [ite_eq_left t,(w (x+2) (by omega) (by omega)).resolve_left
            (fun q=>(h _ t (by omega)).mp q (by omega))]
          decide +kernel
        rw [ite_eq_right t]
        rcases w (x+2) (by omega) (by omega) with g|g <;> rw [g] <;> decide +kernel
      rw [ite_eq_right p,ite_eq_right (show ¬x+2<i by omega)]
      unfold signal
      by_cases e : j≤x
      · rw [ite_eq_left e,ite_eq_left (show j≤x+2 by omega),
          (h _ (by omega) (by omega)).mpr (by omega),(h _ (by omega) (by omega)).mpr (by omega)]
        decide +kernel
      rw [ite_eq_right e,d x (by omega) (by omega) (by omega) (by omega)]
      by_cases t : j≤x+2
      · rw [ite_eq_left t,(w (x+2) (by omega) (by omega)).resolve_left
          (fun p=>(h _ t (by omega)).mp p (by omega))]
        rcases w (x+1) (by omega) (by omega) with s|s <;> rw [s] <;> decide +kernel
      rw [ite_eq_right t]
      rcases w (x+2) (by omega) (by omega) with s|s <;>
        rcases w (x+1) (by omega) (by omega) with p|p <;> rw [s,p] <;> decide +kernel
    rw [step]
    exact ih (fun y p b=>w y p (by omega)) (fun y p b=>h y p (by omega))
      (fun y p a o b=>d y p a o (by omega))


end Shift
end
end Screen.Coast.Narrow
