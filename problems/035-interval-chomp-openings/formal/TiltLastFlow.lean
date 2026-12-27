import ZeroPassBroken
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

namespace Tilt

def states : List (Nat × Nat × Bool) := (145,1,true)::Test.rimQ.states

theorem again {u v : Joint} {e : Bool}
    (t : (s,(x+gap v+gap u)%2,e) ∈ states) (p : u ∈ glyphs) (q : v ∈ glyphs) :
    (stride u v s,x%2,litPair u v e) ∈ states := by
  have ok : (states.all fun r => glyphs.all fun u => glyphs.all fun v =>
    decide ((stride u v r.1,(r.2.1+gap v+gap u)%2,litPair u v r.2.2) ∈ states))=true :=
    by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q
  rw [show ((x+gap v+gap u)%2+gap v+gap u)%2=x%2 by omega] at h
  exact of_decide_eq_true h

theorem endHit {u v w : Joint} {e : Bool}
    (t : (s,(gap w+gap v+gap u)%2,e) ∈ states)
    (p : u ∈ glyphs) (q : v ∈ glyphs) (r : w ∈ glyphs)
    (f : w.q=false) (b : litPair u v e) :
    doneAt u v w Profile.right s=1 := by
  have ok : (states.all fun r => glyphs.all fun u => glyphs.all fun v => glyphs.all fun w =>
    if w.q=false ∧ (litPair u v r.2.2) = true ∧ (gap w+gap v+gap u)%2=r.2.1 then
      doneAt u v w Profile.right r.1 == 1 else true)=true := by decide +kernel
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ t) _ p) _ q) _ r
  simpa only [f,b,and_self,↓reduceIte,beq_iff_eq] using h

theorem flow (m : Nat) {b : Bool}
    (p : Head a j P) (q : ¬ P (3*a+1))
    (f : ∀ i, 1≤i → i≤3+2*m → joint a k P i ∈ glyphs)
    (h : (s,weight a k P (3+2*m)%2,b) ∈ states)
    (r : 3+2*m<j → b=true) :
    CrestRead.inside (joint a k P) Profile.right m s=1 := by
  induction m generalizing s b with
  | zero =>
    rw [CrestRead.inside]
    refine endHit (e:=b) ?_ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) (offB.mpr q) ?_
    · have e : weight a k P 0=0 := by
        unfold weight;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
      rw [show 3+2*0=0+1+1+1 by omega,growW,growW,growW,e,Nat.zero_add] at h
      exact h
    exact stepH p (by omega) (by omega) r p.pos
  | succ m ih =>
    rw [CrestRead.inside]
    refine ih (b:=litPair (joint a k P (3+2*m+2)) (joint a k P (3+2*m+1)) b)
      (fun i l u=>f i l (by omega)) ?_ (stepH p (by omega) (by omega) r)
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,growW,growW] at h
    exact again h (f _ (by omega) (by omega)) (f _ (by omega) (by omega))

end Tilt
end
end Screen.DuoPass.FifthHigh.ZeroRead
