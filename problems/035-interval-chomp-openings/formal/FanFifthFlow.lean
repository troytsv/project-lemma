import FanFifthTrioCap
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

inductive Flow | low | pinch | deep deriving DecidableEq
def Flow.table : Flow → List (Nat × Nat)
  | .deep => [(176,0),(178,1)]
  | .pinch => [(176,0),(177,1),(178,1),(179,0)]
  | .low => [(172,0),(175,1),(176,0),(177,1),(178,1),(179,0),(206,0),(212,1),
      (689,1),(690,0),(691,0),(692,1),(730,0),(731,1)]
def Flow.top : Flow → List (Joint × Joint)
  | .deep => [(solid,first)]
  | .pinch => [(solid,solid),(solid,behindH)]
  | .low => [(solid,solid),(solid,behindH),(solid,first),(solid,Profile.pair),
      (first,solid),(first,behindH)]
def Flow.odd : Flow → List Joint
  | .pinch => [solid]
  | _ => glyphs
def Flow.foot : Flow → List (Joint × Joint)
  | .low => [(solid,behindH)]
  | .pinch => [(behindH,behindH)]
  | .deep => [(behindH,solid),(behindH,behindH)]

theorem Flow.entry (t : Flow) {u v : Joint} {z b : Nat} (h : (u,v)∈t.top)
    (r : (z,b)∈rim) (d : b≤1) (e : (b+gap u+gap v+x)%2=0) :
    (openAt first u v z,x%2)∈t.table := by
  have ok : (rim.all fun p=>t.top.all fun q=>if p.2≤1 then
      decide ((openAt first q.1 q.2 p.1,(p.2+gap q.1+gap q.2)%2)∈t.table)
      else true)=true := by cases t <;> decide +kernel
  have w:=List.all_eq_true.mp (List.all_eq_true.mp ok _ r) _ h
  rw [ite_eq_left d] at w
  rw [show x%2=(b+gap u+gap v)%2 by omega]
  exact of_decide_eq_true w

theorem Flow.step (t : Flow) {u v : Joint} (b : u∈t.odd) (d : v∈glyphs)
    (h : (y,(x+gap v+gap u)%2)∈t.table) :
    (stride u v y,x%2)∈t.table := by
  have ok : (t.table.all fun p=>t.odd.all fun u=>glyphs.all fun v=>
    decide ((stride u v p.1,(p.2+gap u+gap v)%2)∈t.table))=true := by cases t <;> decide +kernel
  have w:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ b) _ d
  rw [show x%2=((x+gap v+gap u)%2+gap u+gap v)%2 by omega]
  exact of_decide_eq_true w

def bright : Tip:=⟨true,true,true⟩
theorem Flow.run (t : Flow) (n z : Nat)
    (g : ∀ i,1≤i→i≤m→joint a k P i∈glyphs)
    (lo : 3+2*n≤m) (b : ∀ i,5≤i→i≤3+2*n→i%2=1→joint a k P i∈t.odd)
    (h : (joint a k P 3,joint a k P 2)∈t.foot)
    (o : joint a k P 1=behindH)
    (p : (z,CrestPass.remains a k P (3+2*n)%2)∈t.table) :
    CrestRead.inside (joint a k P) bright n z=1 := by
  induction n generalizing z with
  | zero =>
    have z0 : CrestPass.remains a k P 1=0 := by
      unfold CrestPass.remains;rw [pop0 (by intros;omega),grow _ (by omega),pop0 (by intros;omega)]
      have nh : P (3*a+(k+1)) := onB.mp (show ink P (3*a+(k+1))=true by
        rw [←Nat.add_assoc];exact congrArg Joint.h o)
      rw [bit0 (P:=CrestPass.hole a P) (by intro v;exact v nh)]
    rw [show 3+2*0=3 by omega,follows _ _ _ (by omega : 1≤2),follows _ _ _ (by omega : 1≤1),z0,Nat.zero_add] at p
    rw [CrestRead.inside,o]
    have ok : (t.table.all fun p=>t.foot.all fun q=>if p.2=(gap q.2+gap q.1)%2 then
      decide (doneAt q.1 q.2 behindH bright p.1=1) else true)=true := by cases t <;> decide +kernel
    have r:=List.all_eq_true.mp (List.all_eq_true.mp ok _ p) _ h
    rw [ite_eq_left rfl] at r
    exact of_decide_eq_true r
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,follows _ _ _ (by omega),
      follows _ _ _ (by omega),show 3+2*n+1+1=3+2*n+2 by omega] at p
    exact ih _ (by omega) (fun i l u e=>b i l (by omega) e)
      (t.step (b _ (by omega) (by omega) (by omega)) (g _ (by omega) (by omega)) p)
#print axioms Flow.run
#print axioms Flow.entry

end
end Screen.DuoPass.FanFifth
