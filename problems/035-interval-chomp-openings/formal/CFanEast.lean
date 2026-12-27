import CFanWest
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem entryE (u : P i) (v : P (a+i)) (t : ¬P (2*a+i))
    (z : P (p+4+i)) (y : ¬P (2*a-(p+3)+i)) : entry a p i P = holeE := by
  simp [entry,holeE,u,v,t,z,y]

def routeE (a j v i : Nat) :=
  if 2*a+i≤v then Mode.full else if i≤j then Mode.pick
  else if i=j+1 then Mode.e0 else if i=j+2 then Mode.e1 else Mode.e

theorem eastStart (lo : 4≤p) (w : 4*p+14≤a) (u : 2*a-3≤v) (b : v+4≤2*a+p)
    (q : j+3=p) : launch a p (short a p j v) (routeE a j v 0) := by
  unfold routeE
  by_cases t : 2*a≤v
  · rw [ite_eq_left (by omega)]
    apply launchFull; intro i l;unfold short duo cut ground D; omega
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  simp [launch,starts]
  have allw (i : Nat) (l : i<3) : short a p j v (a-3+i) := by
    unfold short duo cut ground D; omega
  have allr (i : Nat) (l : i<3) : short a p j v (p+1+i) := by
    unfold short duo cut ground D; omega
  have ee (i : Nat) (l : i<3) : short a p j v (2*a-3+i) ↔ v≠2*a-3+i := by
    unfold short duo cut ground D; omega
  have w0 : short a p j v (a-3) := allw 0 (by decide)
  have r0 : short a p j v (p+1) := allr 0 (by decide)
  have e0 : short a p j v (2*a-3) ↔ v≠2*a-3 := ee 0 (by decide)
  simp [w0,r0,e0,allw 1 (by decide),allw 2 (by decide),allr 1 (by decide),
    allr 2 (by decide),ee 1 (by decide),ee 2 (by decide)]
  omega

theorem Eshape (lo : 4≤p) (w : 4*p+14≤a) (ev : p%2=0) (u : 2*a-3≤v)
    (b : v+4≤2*a+p) (q : j+3=p) :
    Pattern a p (short a p j v) (routeE a j v) true := by
  constructor
  · exact eastStart lo w u b q
  · intro i l
    have first : ∀ k, k≤j → routeE a j v k =
        (if 2*a+k≤v then Mode.full else Mode.pick) := by
      intro k e; simp [routeE,e]
    have out : ∀ k, j<k → routeE a j v k =
        (if k=j+1 then Mode.e0 else if k=j+2 then Mode.e1 else Mode.e) := by
      intro k e
      rw [routeE,ite_eq_right (by omega),ite_eq_right (by omega)]
    rcases (show i<j ∨ i=j ∨ j<i by omega) with h|h|h
    · rw [first i (by omega), first (i+1) (by omega)]
      by_cases t : 2*a+i=v
      · have z : entry a p i (short a p j v)=holeE := by
          apply entryE <;> unfold short duo cut ground D <;> omega
        rw [ite_eq_left (show 2*a+i≤v by omega),ite_eq_right (by omega)]
        simp [z,links]
      have z : entry a p i (short a p j v)=red := by
        apply entryRed <;> unfold short duo cut ground D <;> omega
      split <;> split <;> first | omega | simp [links,z]
    · have z : entry a p i (short a p j v)=holeX := by
        apply entryHole <;> unfold short duo cut ground D <;> omega
      rw [first i (by omega),out (i+1) (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),show decide (i%2=1)=true by simp; omega,z]
      simp [links]
    have z : entry a p i (short a p j v)=afterX := by
      apply entryAfter <;> unfold short duo cut ground D <;> omega
    rw [out i h,out (i+1) (by omega)]
    rcases (show i=j+1 ∨ i=j+2 by omega) with rfl|rfl <;> simp [links,z]
  rw [routeE,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [endings]; unfold short duo cut ground D; omega

end
end Current.Fan
