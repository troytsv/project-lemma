import ZeroPassFlow
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open AtEnd ZeroRead

def closeStates : List (Nat × Nat × Bool) :=
 [(171,0,true),(172,1,true),(174,1,false),(175,0,false),(205,0,false),
  (206,1,false),(212,0,true),(631,0,true),(653,1,false),(727,1,true),(729,0,false)]

def crown : Tip := ⟨true,true,true⟩

theorem tick {u v : Joint} {b : Bool}
    (t : (n,(x+gap v+gap u)%2,b) ∈ closeStates) (p : u ∈ glyphs) (q : v ∈ glyphs) :
    (stride u v n,x%2,raised b u v) ∈ closeStates := by
  have ok : (closeStates.all fun r => glyphs.all fun u => glyphs.all fun v =>
    decide ((stride u v r.1,(r.2.1+gap v+gap u)%2,raised r.2.2 u v) ∈ closeStates))=true :=
    by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q
  rw [show ((x+gap v+gap u)%2+gap v+gap u)%2=x%2 by omega] at h
  exact of_decide_eq_true h

theorem hit {u v w : Joint} {b : Bool}
    (t : (n,(gap w+gap v+gap u)%2,b) ∈ closeStates)
    (p : u ∈ glyphs) (q : v ∈ glyphs) (r : w ∈ glyphs)
    (f : w.q=false) (d : raised b u v=true) :
    doneAt u v w crown n=1 := by
  have ok : (closeStates.all fun r => glyphs.all fun u => glyphs.all fun v => glyphs.all fun w =>
    if w.q=false ∧ raised r.2.2 u v = true ∧ (gap w+gap v+gap u)%2=r.2.1 then
      doneAt u v w crown r.1 == 1 else true)=true := by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q) _ r
  simpa only [f,d,and_self,↓reduceIte,beq_iff_eq] using h

theorem run (m : Nat) {b : Bool} (p : First a j P) (u : 2≤j)
    (f : ∀ i, 1≤i → i≤3+2*m → joint a k P i ∈ glyphs)
    (g : (n,weight a k P (3+2*m)%2,b) ∈ closeStates) (t : 3+2*m<j → b=true) :
    CrestRead.inside (joint a k P) crown m n=1 := by
  induction m generalizing n b with
  | zero =>
    rw [CrestRead.inside]
    refine hit (b:=b) ?_ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
       (f 1 (by omega) (by omega)) (offB.mpr (p.2.2.2 1 (by omega) u))
       (reach p (i:=1) (by omega) (by omega) t u)
    have e : weight a k P 0=0 := by
      unfold weight;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [show 3+2*0=0+1+1+1 by omega,growW,growW,growW,e,Nat.zero_add] at g
    exact g
  | succ m ih =>
    rw [CrestRead.inside]
    refine ih (b:=raised b (joint a k P (3+2*m+2)) (joint a k P (3+2*m+1)))
      (fun i l v=>f i l (by omega)) ?_ (reach p (by omega) (by omega) t)
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,growW,growW] at g
    exact tick g (f _ (by omega) (by omega)) (f _ (by omega) (by omega))

#print axioms run
end
end Screen.DuoPass.FifthHigh.Slant
