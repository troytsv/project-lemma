import CrestPassSettle
import CoastPassUniversal
namespace Screen.DuoPass.FanFifth.DryOne
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t g d n z : Nat} {P Q F B : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

def stage (g v t z:Nat) :=
  if g≤z then 0 else if g=z+1 then 1 else if v<z ∧ z<t then 2 else 3

def pending (k d z:Nat) := if k<d ∧ d≤k+z then 1 else 0

def code (p n:Nat) :=
  if p=0 then 147+n else if p=1 then 544 else if p=2 then 513-40*n else 460+16*n

def follow (p r u w h l n:Nat) : Bool := decide (
  h+l+n≤1 ∧
  (p=0 ∧ u=0 ∧ w=0 ∧ h+l=0 ∧ r=0 ∨
   p=0 ∧ u=0 ∧ w=1 ∧ h=1 ∧ r=1 ∨
   p=0 ∧ u=1 ∧ (w=1 ∧ r=2 ∨ w=0 ∧ r=3) ∨
   p=1 ∧ h+l+n=0 ∧ u+w≤1 ∧ (u=w ∧ r=3 ∨ u≠w ∧ r=2) ∨
   p=2 ∧ w≤u ∧ (u=w ∧ r=2 ∨ u≠w ∧ r=3) ∨
   p=3 ∧ (u=w ∧ r=3 ∨ u≠w ∧ r=2)))

def table (p r n:Nat) (x y:Joint) := decide (
    follow p r (space x.q) (space y.q) (space x.h) (space y.h) n=true →
    let s:=code p (space x.h+space y.h+n)
    stride x y s=code r n ∧
    (r=3 → doneAt x y ⟨false,true,decide (n=0),true⟩ Profile.right s=1))

theorem verify : ([0,1,2,3].all fun p=>[0,1,2,3].all fun r=>[0,1].all fun n=>
    glyphs.all fun x=>glyphs.all fun y=>table p r n x y)=true := by
  decide +kernel

theorem advance {x y:Joint} {p r n:Nat} (v:p≤3) (u:r≤3) (w:n≤1)
    (a:x∈glyphs) (b:y∈glyphs)
    (z:follow p r (space x.q) (space y.q) (space x.h) (space y.h) n=true) :
    let s:=code p (space x.h+space y.h+n)
    stride x y s=code r n ∧
    (r=3 → doneAt x y ⟨false,true,decide (n=0),true⟩ Profile.right s=1) := by
  have t : table p r n x y=true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp verify p (by simp;omega)) r (by simp;omega)) n (by simp;omega)) x a) y b
  exact of_decide_eq_true t z

#print axioms advance

end
end Screen.DuoPass.FanFifth.DryOne

