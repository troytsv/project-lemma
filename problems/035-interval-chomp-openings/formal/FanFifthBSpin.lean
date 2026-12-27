import FanFifthELower
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Spin
def piece (q h : Bool) : Joint := ⟨q,true,h,true⟩
def rail (b p d w : Bool) : Nat :=
 if b then (if p=d then (if w then 177 else 178) else (if w then 176 else 179))
 else if p then (if d then (if w then 216 else 199) else (if w then 200 else 215))
 else if d then 197 else 198
def track (b p d : Bool) (n : Nat) := n=rail b p d false ∨ n=rail b p d true
instance (b p d : Bool) (n : Nat) : Decidable (track b p d n) := by unfold track;infer_instance

theorem swing (b p d w q h : Bool)
    (l : p=true → q=true) (r : d=true → h=true) :
    track b p d (stride solid (piece q h) (rail b (p || !q) (d || !h) w)) := by
  revert b p d w q h
  decide +kernel

theorem top (b q w : Bool) {r : Nat} {u v : Bool} (a :
   (r=7 ∧ u=v ∧ w=true) ∨ ((r=15 ∨ r=16) ∧ u=false ∧ v=true ∧ w=true) ∨
   (r=7 ∧ u=false ∧ v=true ∧ w=false)) :
   track b q (!w) (openAt (piece u (!b)) (piece v true) (piece q true) r) := by
  rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl|rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · revert b q u
    decide +kernel
  · revert b q
    decide +kernel
  · revert b q
    decide +kernel
  · revert b q
    decide +kernel

theorem high (b q : Bool) :
   track b q false (openAt (piece false (!b)) solid (piece q false) 7) := by
  revert b q
  decide +kernel

theorem done (b w : Bool) (z d : Fin 5) (u : z.val≠1) (v : d.val<4) :
    doneAt (piece (decide (3≠z.val)) (decide (3≠d.val))) (piece (decide (2≠z.val)) (decide (2≠d.val)))
      (piece false (decide (1≠d.val))) ⟨true,true,b⟩
      (stride solid (piece (decide (4≠z.val)) false) (rail b (decide (0<z.val)) (decide (0<d.val)) w))=1 := by
  revert b w z d
  decide +kernel
end Spin
end Ends
end
end Screen.DuoPass.FanFifth
