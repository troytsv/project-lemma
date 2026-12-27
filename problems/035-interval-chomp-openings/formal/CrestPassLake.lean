import CrestPassWings
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Lake
variable {h n t j : Nat}


inductive Context
  | start (s : Nat)
  | boot (s : Nat)
  | step (s : Nat)
deriving DecidableEq

def bootAt (u v : Joint) (s : Nat) :=
  hop A14 v.u (hop A13 v.h (hop A12 v.d (hop A11 v.q (hop A10 u.u (hop A9 u.h (hop A8 u.d (hop A7 u.q s)))))))

def stepAt (u : Joint) (s : Nat) :=
  hop A23 u.u (hop A22 u.h (hop A21 u.d (hop A20 u.q (hop A19 true s))))

def takeOne (p : Joint) : Context → Nat
  | .boot s => hop A18 p.u (hop A17 p.h (hop A16 p.d (hop A15 p.q s)))
  | .step s => hop A27 p.u (hop A26 p.h (hop A25 p.d (hop A24 p.q s)))
  | .start _ => 0

def takeTwo (p q : Joint) : Context → Context
  | .start s => .boot (bootAt p q s)
  | w => .step (stepAt q (takeOne p w))

def blank : Joint := ⟨true,true,false,false⟩

inductive Tag
  | base
  | pairs
  | flat
  | side
  | sidepair
  | hgap
  | north
  | pp
  | pg
  | pafter
  | d9
  | dp
  | dend
  | dk
  | ng
  | nend
deriving DecidableEq

def states : Tag → List Context
  | .base => [.boot 52,.step 241,.start 7]
  | .pairs => [.boot 65,.boot 59,.step 248,.step 254,.step 262,.step 354,.step 367,.step 371,.step 412,.step 457,.step 461,.step 657,.step 661,.step 700,.step 948,.step 1218]
  | .flat => [.boot 73,.boot 70,.boot 60,.step 249,.step 259,.step 261,.step 323,.step 355,.step 370,.step 380,.step 386,.step 413,.step 415,.step 416,.step 458,.step 663,.step 699]
  | .side => [.boot 68,.step 257,.start 16]
  | .sidepair => [.boot 77,.boot 73,.step 249,.step 261,.step 265,.step 355,.step 370,.step 458,.step 470,.step 663,.step 699]
  | .hgap => [.boot 74,.step 262,.step 371,.step 417,.step 457,.step 700]
  | .north => [.boot 68,.step 257,.start 16]
  | .pp => [.boot 68,.step 257,.start 16]
  | .pg => [.boot 73,.step 249,.step 261,.step 355,.step 370,.step 663]
  | .pafter => [.boot 74,.step 262,.step 371,.step 417]
  | .d9 => [.boot 49,.step 238,.start 6]
  | .dp => [.boot 61,.step 250,.step 423]
  | .dend => [.step 421,.step 422]
  | .dk => [.boot 43,.step 99,.start 13]
  | .ng => [.boot 46,.step 102,.step 168]
  | .nend => [.boot 45,.step 101,.step 169]

def arrows : Tag → List (Tag × Joint × Joint)
  | .base => [(.base,blank,blank),(.pairs,solid,solid),(.pairs,Profile.first,Profile.first),(.flat,Profile.first,solid)]
  | .pairs => [(.pairs,solid,solid),(.pairs,Profile.first,Profile.first),(.flat,Profile.first,solid)]
  | .flat => [(.flat,solid,solid)]
  | .side => [(.side,blank,blank),(.sidepair,solid,solid),(.sidepair,Profile.first,Profile.first),(.hgap,Profile.first,solid),(.flat,Profile.first,Profile.first)]
  | .sidepair => [(.sidepair,solid,solid),(.sidepair,Profile.first,Profile.first),(.hgap,Profile.first,solid),(.flat,Profile.first,Profile.first)]
  | .hgap => [(.hgap,solid,solid),(.flat,Profile.first,solid),(.flat,solid,Profile.first)]
  | .north => [(.north,blank,blank),(.flat,blank,solid)]
  | .pp => [(.pp,blank,blank),(.pg,Profile.first,Profile.first),(.pafter,Profile.first,solid)]
  | .pg => [(.pg,solid,solid),(.pg,Profile.first,Profile.first),(.pafter,Profile.first,solid),(.pairs,behindH,solid),(.pairs,solid,behindH),(.pairs,Profile.pair,Profile.first),(.pairs,Profile.first,Profile.pair),(.flat,Profile.pair,solid),(.flat,Profile.first,behindH)]
  | .pafter => [(.pafter,solid,solid),(.flat,behindH,solid),(.flat,solid,behindH)]
  | .d9 => [(.d9,lastN,lastN),(.dp,behindH,dropD)]
  | .dp => [(.dp,Profile.first,Profile.first),(.dend,Profile.first,Profile.pair),(.dend,Profile.pair,Profile.first)]
  | .dend => [(.dend,Profile.first,Profile.first)]
  | .dk => [(.dk,blank,blank),(.ng,Profile.first,Profile.first),(.nend,Profile.first,blank)]
  | .ng => [(.ng,Profile.first,Profile.first),(.nend,blank,Profile.first),(.nend,Profile.first,blank)]
  | .nend => [(.nend,Profile.first,Profile.first)]

def final : Tag → List (Joint × Joint × Joint × Joint)
  | .base => []
  | .pairs => []
  | .flat => [(solid,behindH,solid,behindH)]
  | .side => []
  | .sidepair => []
  | .hgap => [(Profile.first,behindH,solid,behindH),(solid,Profile.pair,solid,behindH),(solid,behindH,Profile.first,behindH),(solid,behindH,solid,Profile.pair)]
  | .north => []
  | .pp => []
  | .pg => []
  | .pafter => [(behindH,behindH,solid,behindH),(solid,behindH,behindH,behindH)]
  | .d9 => []
  | .dp => [(Profile.pair,Profile.pair,Profile.first,Profile.pair),(Profile.first,Profile.pair,Profile.pair,Profile.pair)]
  | .dend => [(Profile.first,Profile.pair,Profile.first,Profile.pair)]
  | .dk => []
  | .ng => [(blank,Profile.pair,Profile.first,Profile.pair),(Profile.first,lastN,Profile.first,Profile.pair),(Profile.first,Profile.pair,blank,Profile.pair)]
  | .nend => [(Profile.first,Profile.pair,Profile.first,Profile.pair)]

theorem progress {w z : Tag} {p q : Joint} {c : Context}
    (d : c ∈ states w) (e : (z,p,q) ∈ arrows w) : takeTwo p q c ∈ states z := by
  have ok : ((states w).all fun s => (arrows w).all fun a =>
    decide (takeTwo a.2.1 a.2.2 s ∈ states a.1)) = true := by
    cases w <;> decide +kernel
  rw [List.all_eq_true] at ok
  specialize ok c d
  rw [List.all_eq_true] at ok
  specialize ok _ e
  exact of_decide_eq_true ok

theorem finish {w : Tag} {p q y z : Joint} {c : Context}
    (d : c ∈ states w) (e : (p,q,y,z) ∈ final w) :
    doneAt q y z Profile.right (takeOne p c)=1 := by
  have ok : ((states w).all fun s => (final w).all fun a =>
    doneAt a.2.1 a.2.2.1 a.2.2.2 Profile.right (takeOne a.1 s) == 1) = true := by
    cases w <;> decide +kernel
  rw [List.all_eq_true] at ok
  specialize ok c d
  rw [List.all_eq_true] at ok
  specialize ok _ e
  exact beq_iff_eq.mp ok

#print axioms progress
#print axioms finish
end Lake

end
end Screen.DuoPass.FifthHigh
