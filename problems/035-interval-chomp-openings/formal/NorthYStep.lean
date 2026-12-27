import ArchCrestRead
import DuoPassY
namespace Screen.DuoPass.Y
open Interval Current Current.Wide Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t n r u : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

def midJ (i t j : Nat) : Joint := if j=1 ∨ j=i then pair else
  if j=t then ⟨true,true,false,false⟩ else first

def remain (i t j : Nat) : Nat := if t≤j then 86 else if i≤j then 81 else 113

theorem advance (r : i<t) (d : 3≤j) :
    stride (midJ i t (j+2)) (midJ i t (j+1)) (remain i t (j+2))=remain i t j := by
  unfold midJ remain
  repeat' first | split | omega | decide +kernel

theorem midCheck {f : Nat → Joint} (l : 2≤i) (v : i<t) (u : t<3+2*m+3)
    (h : ∀ j, 1≤j → j≤3+2*m+3 → f j=midJ i t j) :
    CrestRead.inside f right m (header m f 13)=1 := by
  have e:header m f 13=remain i t (3+2*m):=by
    rw [header,h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]
    unfold midJ remain
    repeat' first | split | omega | decide +kernel
  rw [e]
  clear e u
  induction m with
  | zero =>
    rw [CrestRead.inside,h 3 (by omega) (by omega),h 2 (by omega) (by omega),h 1 (by omega) (by omega)]
    unfold midJ remain
    repeat' first | split | omega | decide +kernel
  | succ m ih =>
    rw [CrestRead.inside,h _ (by omega) (by omega),h _ (by omega) (by omega),show 3+2*(m+1)=3+2*m+2 by omega,
      advance v (by omega)]
    exact ih fun j l r=>h _ l (by omega)
#print axioms midCheck
end
end Screen.DuoPass.Y
