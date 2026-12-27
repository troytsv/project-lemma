import CFanZero
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem entryDrab {b : Bool} (u : P i ↔ b=false) (v : ¬P (a+i)) (t : ¬P (2*a+i))
    (z : P (p+4+i)) (y : ¬P (2*a-(p+3)+i)) : entry a p i P = drab b := by
  cases b <;> simp at u <;> simp [entry,drab,u,v,t,z,y]

def routeW (j i : Nat) := if i<j then Mode.full else if i=j then Mode.wx else Mode.w

theorem Wshape (lo : 4≤p) (w : 4*p+14≤a) (u : 2≤j) (v : j+2≤p) (e : j%2=0) :
    Pattern a p (short a p j (a+j-1)) (routeW j) true := by
  constructor
  · rw [routeW,ite_eq_left (by omega)]
    apply launchFull; intro i b; unfold short duo cut ground D; omega
  · intro i b
    rcases (show i+1<j ∨ i+1=j ∨ i=j ∨ j<i by omega) with h|h|h|h
    · have z : entry a p i (short a p j (a+j-1))=red := by
        apply entryRed <;> unfold short duo cut ground D <;> omega
      simp [routeW,ite_eq_left h,ite_eq_left (show i<j by omega),links,z]
    · have z : entry a p i (short a p j (a+j-1))=drab false := by
        apply entryDrab <;> simp [short,duo,cut,ground,D] <;> omega
      rw [routeW,routeW,ite_eq_left (show i<j by omega),
        ite_eq_right (show ¬i+1<j by omega),ite_eq_left h,
        show decide (i%2=1)=true by simp;omega,z]
      simp [links]
    · have z : entry a p i (short a p j (a+j-1))=holeX := by
        apply entryHole <;> unfold short duo cut ground D <;> omega
      subst j
      simp [routeW,links,z]
    have z : entry a p i (short a p j (a+j-1))=afterX := by
      apply entryAfter <;> unfold short duo cut ground D <;> omega
    rw [routeW,routeW,ite_eq_right (show ¬i<j by omega),ite_eq_right (show i≠j by omega),
      ite_eq_right (show ¬i+1<j by omega),ite_eq_right (show i+1≠j by omega)]
    simp [links,z]
  rw [routeW,ite_eq_right (show ¬p<j by omega),ite_eq_right (show p≠j by omega)]
  simp [endings];unfold short duo cut ground D;omega

end
end Current.Fan
