import CCoveArmBlue
import CCoveArmGreen
import CCoveArmBefore
import CCoveArmAfter
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem nextPair (r : Nat) (e : i%2=0) (b : mode p t j) :
    Path key (pg r) (bk r) (label t j i r) (band a p t j i 2)
       (pg (r+1)) (bk (r+1)) (label t j (i+2) (r+1)) := by
  rcases b with ⟨rfl,_,_,ej⟩|rfl|rfl
  · rcases Nat.lt_trichotomy j i with v|v|v
    · have v₁ : j<i+2 := by omega
      simpa [label,lengths,tile,double,stroke,v,v₁,show i≠j by omega,show i+1≠j by omega,
        show j≤i by omega,show j≤i+1 by omega] using
          (hopAfter (a:=a) (p:=p) (i:=i) r)
    · subst i
      simpa [label,lengths,tile,double,stroke] using (hopCross (a:=a) (p:=p) (i:=j) r)
    have u : i+2≤j := by omega
    simpa [label,lengths,tile,double,stroke,show ¬j<i by omega,
      show ¬j<i+2 by omega,show i≠j by omega,show i+1≠j by omega,
      show ¬j≤i by omega,show ¬j≤i+1 by omega] using (hopBefore (a:=a) (p:=p) (i:=i) r)
  · simpa [label,lengths,tile,double,stroke] using (hopBlue (a:=a) (p:=p) (i:=i) r)
  simpa [label,lengths,tile,double,stroke] using (hopGreen (a:=a) (p:=p) (i:=i) r)

theorem restPath (r : Nat) (q : i+2*k=p) (e : i%2=0) (b : mode p t j) :
    Path key (pg r) (bk r) (label t j i r) (band a p t j i (2*k)) P96 B96 (lamp t) := by
  induction k generalizing i r with
  | zero =>
    rcases b with ⟨rfl,_,u,_⟩|rfl|rfl
    · have h : j<i := by omega
      simp only [label,show (0:Nat)≠1 by decide,show (0:Nat)≠2 by decide,h,↓reduceIte]
      exact haltAfter r
    · exact haltBlue r
    exact haltGreen r
  | succ k ih =>
    rw [Nat.mul_succ,band2]
    exact (nextPair r e b).along (ih (i:=i+2) (r+1) (by omega) (by omega))
#print axioms restPath
end
end Current.Cove
