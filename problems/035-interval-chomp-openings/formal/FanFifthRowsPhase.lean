import ZeroPassPaired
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
open FifthHigh FifthHigh.ZeroRead
namespace Torch
def mark (b j : Nat) (v : Bool) : Joint := ⟨v,true,decide (j≠b),true⟩
def stepAt (b j d : Nat) := if b≤j then 179 else if d%2=0 then 178 else 176

theorem start {b j d : Nat} (v : Bool) (_e : b%2=0) (l : 2≤b) (w : b≤j) (f : b<j → v=true)
    (p : (d+(!v).toNat)%2=0) :
    openAt Profile.first solid (mark b j v) 7=stepAt b (j-1) d := by
  cases v <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at p
  all_goals
    by_cases h:j=b <;> simp only [mark,stepAt,ne_eq,h,
      not_true_eq_false,not_false_eq_true,decide_true,decide_false]
  all_goals try simp at f

  all_goals repeat' first | omega | split | decide +kernel

theorem step {b j d : Nat} (u v : Bool) (e : b%2=0) (r : j%2=1)
    (f : b<j+2 → u=true) (g : b<j+1 → v=true)
    (p : b≤j+2 → (d+(!v).toNat+(!u).toNat)%2=0) :
    stride (mark b (j+2) u) (mark b (j+1) v)
      (stepAt b (j+2) (d+(!v).toNat+(!u).toNat))=stepAt b j d := by
  have H : j+2≠b:=by omega
  cases u <;> cases v <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at p ⊢
  all_goals
    by_cases t:j+1=b <;> simp only [mark,stepAt,ne_eq,H,t,
      not_true_eq_false,not_false_eq_true,decide_true,decide_false]
  all_goals try simp at f
  all_goals try simp at g
  all_goals repeat' first | omega | split | decide +kernel

theorem finish {b : Nat} (v : Bool) (l : 2≤b) (e : b%2=0) (f : b<3 → v=true) :
    doneAt (mark b 3 v) (mark b 2 false) (mark b 1 false)
      ⟨true,true,true⟩ (stepAt b 3 (1+1+(!v).toNat))=1 := by
  have h : 1≠b:=by omega
  have g : 3≠b:=by omega
  cases v <;> by_cases t:2=b <;> simp only [mark,stepAt,ne_eq,h,g,t,
    Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false,not_true_eq_false,not_false_eq_true,decide_true,decide_false]
  all_goals try simp at f
  all_goals repeat' first | contradiction | omega | split | decide +kernel
end Torch
end
end Screen.DuoPass.FanFifth
