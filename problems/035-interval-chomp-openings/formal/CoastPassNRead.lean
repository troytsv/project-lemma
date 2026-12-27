import CoastPassNProfile
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable {m : Nat}
theorem nRead {g : Nat → Joint} (l : 3≤i) (e : i%2=1) (u : i<t) (b : t≤3+2*m+3)
    (p : i<j) (q : j=3+2*m+2 ∨ 3+2*m+3<j)
    (step : ∀ z, 1≤z → z≤3+2*m+3 →
      g z=⟨decide (z≠i ∧ z≠j),true,false,decide (z≠t)⟩)
    (choice : y=k ↔ (t=3+2*m+3 ∧ j≠3+2*m+2) ∨ (t<3+2*m+3 ∧ j=3+2*m+2)) :
    inside g right m (header m g (if y=k then 13 else 11))=1 := by
  have atI : g i=pair := by
    rw [step _ (by omega) (by omega)]
    simp [pair,show i≠t by omega]
  have rest (z) (d : 1≤z) (h : z≤3+2*m+3) (r : z≠t) (a : z≠i) (c : z≠3+2*m+2) :
      g z=first := by
    rw [step _ d h]
    simp [first,r,a,show z≠j by omega]
  by_cases coincident : t=j
  · have h : t=3+2*m+2 := by omega
    rw [ite_eq_left (by omega : y=k)]
    refine penNorth m l e (by omega) atI ?_ (fun z d b a c=>rest z d b (by omega) a c)
    rw [step _ (by omega) (by omega)]
    simp [←coincident,←h]
  refine readNorth m l e u b atI ?_ rest ?_ ?_ ?_
  · rw [step _ (by omega) (by omega)]
    simp [notch,show t≠i by omega,coincident]
  · intro h r
    rw [step _ (by omega) (by omega)]
    by_cases d : j=3+2*m+2
    · right; refine ⟨?_,by split <;> omega⟩
      simp [pair,d,show 3+2*m+2≠t by omega]
    left; refine ⟨?_,by split <;> omega⟩
    simp [first,show 3+2*m+2≠t by omega,show 3+2*m+2≠i by omega,show 3+2*m+2≠j by omega]
  · intro;split <;> omega
  intro;split <;> omega
#print axioms nRead
end
end Current.Wide.Arch.CoastPass
