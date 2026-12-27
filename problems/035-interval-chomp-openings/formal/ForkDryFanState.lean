import FanFifthTilesLand
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

def states : List (Bool × Nat × Nat) :=
  [(false,212,0),(false,175,0),(false,206,1),(false,172,1),
   (true,178,1),(true,689,1),(true,176,0),(true,731,1),(true,691,0)]
def ordinary := [solid,behindH]
def special := [(first,behindH),(pair,solid),(behindH,first),(pair,behindH),(behindH,pair)]
def miss (g : Joint) := if g.q then 0 else 1

theorem step (e : Bool) (s p : Nat) (g h : Joint) (a:(e,s,p)∈states)
    (b:g∈ordinary) (c:h∈ordinary) :
    (e,stride g h s,(p+miss g+miss h)%2)∈states ∧
    ((p+miss g+miss h)%2=0 → doneAt g h behindH ⟨true,true,e⟩ s=1) := by
  have w : (states.all fun v=>ordinary.all fun g=>ordinary.all fun h=>
      decide ((v.1,stride g h v.2.1,(v.2.2+miss g+miss h)%2)∈states ∧
       ((v.2.2+miss g+miss h)%2=0 → doneAt g h behindH ⟨true,true,v.1⟩ v.2.1=1)))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    w _ a) _ b) _ c)

theorem trigger (e u : Bool) (v g h : Joint) (b:(v,g)∈special) (c:h∈ordinary) :
    let p := 1+miss v+miss g+miss h
    let s := frame e u v
    (e,stride g h s,p%2)∈states ∧ (p%2=0 → doneAt g h behindH ⟨true,true,e⟩ s=1) := by
  have w : (special.all fun t=>ordinary.all fun h=>[true,false].all fun e=>[true,false].all fun u=>
      let p:=1+miss t.1+miss t.2+miss h
      let s:=frame e u t.1
      decide ((e,stride t.2 h s,p%2)∈states ∧
       (p%2=0 → doneAt t.2 h behindH ⟨true,true,e⟩ s=1)))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp w _ b) _ c) e (by cases e <;> simp)) u (by cases u <;> simp))

end
end Screen.DuoPass.FanFifth.WideSplit

