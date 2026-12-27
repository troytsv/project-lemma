import CFanWest
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

def routeR (p v i : Nat) := if p+4+i≤v then Mode.r else Mode.done

theorem Rshape (lo : 4≤p) (w : 4*p+14≤a)
    (u : p<v) (b : v≤2*p+3) (e : v≠p+2) :
    Pattern a p (short a p 0 v) (routeR p v) true := by
  constructor
  · have allw (i : Nat) (l : i<3) : short a p 0 v (a-3+i) := by
      unfold short duo cut ground D; omega
    have rr (i : Nat) (l : i<3) : short a p 0 v (p+1+i) ↔ v≠p+1+i := by
      unfold short duo cut ground D; omega
    have ee (i : Nat) (l : i<3) : short a p 0 v (2*a-3+i) ↔ v<p+1+i := by
      unfold short duo cut ground D; omega
    have w0 : short a p 0 v (a-3) := allw 0 (by decide)
    have r0 : short a p 0 v (p+1) ↔ v≠p+1 := rr 0 (by decide)
    have e0 : short a p 0 v (2*a-3) ↔ v<p+1 := ee 0 (by decide)
    unfold routeR
    split <;> simp [launch,starts,w0,r0,e0,allw 1 (by decide),allw 2 (by decide),
      rr 1 (by decide),rr 2 (by decide),ee 1 (by decide),ee 2 (by decide)] <;> omega
  · intro i l
    by_cases t : p+4+i=v
    · have z : entry a p i (short a p 0 v)=holeR (decide (i=0)) := by
        by_cases h : i=0 <;> simp [entry,holeR,h] <;>
          unfold short duo cut ground D <;> omega
      rw [routeR,routeR,ite_eq_left (show p+4+i≤v by omega),ite_eq_right (by omega)]
      simp [links,z]
    have z : entry a p i (short a p 0 v)=drab (decide (i=0)) := by
      apply entryDrab <;> simp [short,duo,cut,ground,D] <;> omega
    rw [routeR,routeR]
    split <;> split <;> first | omega | simp [links,z]
  rw [routeR,ite_eq_right (by omega)]
  simp [endings];unfold short duo cut ground D;omega

end
end Current.Fan
