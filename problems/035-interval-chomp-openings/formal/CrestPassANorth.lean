import CrestPassAD
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Incline
open CoastPass
variable {t : Nat}

def field (y j : Nat) := if j=y then dark else if j+1=y then both else lit

theorem northOutside {g : Nat → Slot} (r : Nat) (wide : 2≤r)
    (pick : y=n+1 ∨ y=n+3 ∨ y=n+4)
    (slots : ∀ j, n<j → j≤n+(1+2*r) → g j=field y j) :
    outside n g r 3 = if y=n+1 then 5 else if y=n+3 then 12 else 11 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases small : r=1
    · subst r
      rw [outside,outside,outside,slots _ (by omega) (by omega),slots _ (by omega) (by omega),
        slots _ (by omega) (by omega),slots _ (by omega) (by omega),slots _ (by omega) (by omega)]
      rcases pick with h|h|h <;> rw [h] <;>
        simp only [field,Nat.add_assoc,Nat.add_left_cancel_iff] <;> decide +kernel
    rw [outside,slots _ (by omega) (by omega),slots _ (by omega) (by omega),
      field,ite_eq_right (by omega),ite_eq_right (by omega),field,ite_eq_right (by omega),
      ite_eq_right (by omega),show shrink lit lit 3=3 by decide +kernel]
    exact ih (by omega) fun j l u=>slots j l (by omega)

def northJoint (b : Bool) (t j : Nat) : Joint := ⟨b,true,false,decide (j≠t)⟩

theorem northRead {g : Nat → Joint} {p : Bool} (m : Nat) (d : 3≤i) (o : i%2=1)
    (u : i<t) (b : t≤3+2*m+3) (v : i<3+2*m+2)
    (step : ∀ z, 1≤z → z<3+2*m+2 → g z=northJoint (decide (z≠i)) t z)
    (h : g (3+2*m+2)=northJoint p t (3+2*m+2))
    (j : g (3+2*m+3)=northJoint p t (3+2*m+3))
    (start : (t=3+2*m+3 ∧ s=5) ∨ (t<3+2*m+3 ∧ s=12)) :
    inside g right m (header m g s)=1 := by
  have above (z) (l : 1≤z) (v : z<3+2*m+2) (r : z≠i) (e : z≠t) : g z=first := by
    rw [step z l v]
    simp [northJoint,r,e,first]
  have atI : g i=pair := by
    rw [step _ (by omega) (by omega)]
    simp [northJoint,pair,show i≠t by omega]
  rw [header,j,h]
  by_cases last : t=3+2*m+3
  · rw [above _ (by omega) (by omega) (by omega) (by omega),show s=5 by omega,
      show t=3+2*m+3 by omega]
    apply oneGap m d o (by omega) _ atI (fun z l v r=>above z l (by omega) r (by omega))
    cases p <;> simp only [northJoint,ne_eq,show 3+2*m+2≠3+2*m+3 by omega,
      not_false_eq_true,not_true_eq_false,decide_true,decide_false] <;> decide +kernel
  rw [show s=12 by omega]
  have zero : northJoint p t (3+2*m+3)=⟨p,true,false,true⟩ := by
    simp [northJoint,show 3+2*m+3≠t by omega]
  rw [zero]
  by_cases pen : t=3+2*m+2
  · rw [above _ (by omega) (by omega) (by omega) (by omega),pen]
    apply oneGap m d o (by omega) _ atI (fun z l v r=>above z l (by omega) r (by omega))
    cases p <;> simp only [northJoint,ne_eq,not_true_eq_false,decide_false] <;> decide +kernel
  rw [show northJoint p t (3+2*m+2)=⟨p,true,false,true⟩ by
    simp [northJoint,show 3+2*m+2≠t by omega]]
  have atT : g t=notch := by
    rw [step t (by omega) (by omega)]
    simp [northJoint,notch,show t≠i by omega]
  by_cases edge : t=3+2*m+1
  · rw [←edge,atT]
    apply oneGap m d o (by omega) _ atI (fun z l v r=>above z l (by omega) r (by omega))
    cases p <;> decide +kernel
  rw [above _ (by omega) (by omega) (by omega) (by omega)]
  apply twoGaps (v:=first) (accept:=fun s=>s=110) _ _ _ m d o u (by omega) _ atI atT
    (fun z l v a=>above z l (by omega) a (by omega))
    (fun z l v=>above z (by omega) (by omega) (by omega) (by omega))
  · rintro _ rfl;decide +kernel
  · rintro _ rfl _;decide +kernel
  · rintro _ rfl _;decide +kernel
  cases p <;> decide +kernel

#print axioms northOutside
#print axioms northRead
end Incline
end
end Current.Wide.Arch.CrestPass
