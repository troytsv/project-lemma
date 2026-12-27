import CrestPassWings
import FinalShelf
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

/-- B ordinary, Z cleared by D2, Q two short-row attacks, H opposite-row attacks, N last N. -/
inductive Stage where
 | b | z | q | h | n | bm | zm | qm | hm | f | fz | fresh | fq | fh | fn | fb | small
 deriving DecidableEq,Repr

def dark (l:Stage) : Bool := decide (l=.z ∨ l=.zm ∨ l=.fz)
def seed (l:Stage) (p q:Joint) (s:Nat) :=
  if s=0 then if dark l then openAt lastN p q 6 else openAt ⟨true,true,false,false⟩ p q 7
  else stride p q s
def thin : Joint := ⟨true,true,false,false⟩
def arrows : Stage → List (Joint × Joint × Stage)
 | .b => [(thin,thin,.b),(solid,solid,.bm),(first,first,.bm),(first,solid,.f)]
 | .z => [(lastN,lastN,.z),(behindH,behindH,.zm),(Profile.pair,Profile.pair,.zm),(Profile.pair,behindH,.fz)]
 | .q => [(thin,thin,.q),(solid,solid,.qm),(first,first,.qm),(first,behindH,.fresh)]
 | .h => [(thin,thin,.h),(solid,behindH,.hm),(first,Profile.pair,.hm),(first,behindH,.fh),(first,Profile.pair,.f)]
 | .n => [(thin,thin,.n),(thin,solid,.fn)]
 | .bm => [(solid,solid,.bm),(first,first,.bm),(first,solid,.f)]
 | .zm => [(behindH,behindH,.zm),(Profile.pair,Profile.pair,.zm),(Profile.pair,behindH,.fz)]
 | .qm => [(solid,solid,.qm),(first,first,.qm),(first,behindH,.fresh)]
 | .hm => [(solid,solid,.hm),(first,first,.hm),(first,solid,.fh),(first,first,.f)]
 | .f => [(solid,solid,.f)]
 | .fz => [(behindH,behindH,.fz)]
 | .fresh | .fq => [(solid,solid,.fq),(solid,behindH,.f),(behindH,solid,.f)]
 | .fh => [(solid,solid,.fh),(solid,first,.f),(first,solid,.f)]
 | .fn => [(solid,solid,.fn),(solid,first,.fb)]
 | .fb => []
 | .small => [(solid,solid,.small)]
def starts : List (Stage × Nat) := [(.b,0),(.z,0),(.q,0),(.h,0),(.n,0),(.small,0)]
def bank : List (Stage × Nat) :=
  [(.b, 0), (.z, 0), (.q, 0), (.h, 0), (.n, 0), (.small, 0), (.b, 139), (.bm, 148), (.bm, 145),
   (.f, 146), (.z, 120), (.zm, 134), (.zm, 127), (.fz, 128), (.q, 139), (.qm, 148), (.qm, 145),
   (.fresh, 143), (.h, 139), (.hm, 147), (.hm, 142), (.fh, 143), (.f, 142), (.n, 139), (.fn, 141),
   (.small, 148), (.bm, 473), (.f, 513), (.bm, 131), (.zm, 538), (.fz, 539), (.zm, 491), (.zm, 487),
   (.fz, 499), (.qm, 473), (.fresh, 544), (.qm, 131), (.fq, 131), (.f, 204), (.hm, 513), (.fh, 473),
   (.hm, 146), (.hm, 130), (.fh, 131), (.f, 130), (.fn, 451), (.fb, 450), (.fz, 1007), (.fq, 460)]
def final (l:Stage) (s:Nat) : Bool :=
  match l with
  | .f | .fb => decide (doneAt behindH solid behindH right s=1)
  | .fq => decide (doneAt behindH behindH behindH right s=1)
  | .fz => decide (doneAt behindH dropD Profile.pair noQ s=1)
  | .small => decide (s=0 ∨ (doneAt Profile.pair solid behindH right s=1 ∧
      doneAt behindH first behindH right s=1 ∧ doneAt behindH solid Profile.pair right s=1))
  | _ => true

theorem initial : starts.all (fun p=>decide (p∈bank))=true:=by decide +kernel
def changes (x:Stage × Nat) : Bool := (arrows x.1).all fun (p,q,l)=>
  let d:=seed x.1 p q x.2
  decide ((l,d)∈bank ∧ dark l=dark x.1 ∧ d≠0)
theorem checked : bank.all changes=true:=by decide +kernel
theorem last : bank.all (fun p=>final p.1 p.2)=true:=by decide +kernel

variable {L L':Stage} {p q:Joint}
theorem jump (h:(p,q,L')∈arrows L) (w:(L,x)∈bank) :
    (L',seed L p q x)∈bank ∧ dark L'=dark L ∧ seed L p q x≠0 :=
  by
    have good : changes (L,x)=true:=List.all_eq_true.mp checked (L,x) w
    unfold changes at good
    have result:=List.all_eq_true.mp good (p,q,L') h
    exact of_decide_eq_true result
theorem jumpEnd (h:(L,x)∈bank) : final L x=true :=
  List.all_eq_true.mp last _ h

#print axioms jump
#print axioms jumpEnd
end Wind
end
end Screen.Coast.GapPass
