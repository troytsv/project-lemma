import CoastPassUniversal
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000


theorem covered (s : Bounds a c k n) (f : Room a c (3*a) P)
    (pt : P (4*a+k+i)) (l : i≤x) (u : x≤k+i) : P (3*a+x) := by
  have :=s.sum
  have d : D a c (3*a+x) (4*a+k+i) := by unfold D;omega
  obtain ⟨h,g⟩:=(Gap.physicalD s.region).mp d
  exact f.ok.2 _ pt _ (fullAfter s.region (by omega : 2*a≤3*a) x) h g

theorem north (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (_q2 : ¬P (3*a+2))
    (t : Nat) (_l : 1≤t) (r : t≤n) (g : ∃ i, 3≤i ∧ i≤n ∧ P (4*a+k+i)) :
    ¬goodAt a c off P (2*a+k+t) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨i,l,u,p⟩:=g
  exact Narrow.allLow s f q0 q1 (covered s f p (by omega) (by omega)) _ (by omega)

#print axioms north
end
end Screen.Coast.GapPass
