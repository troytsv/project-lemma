import EdgeFifthGap
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {f : Nat → Joint}

theorem evenRead (m : Nat) (l : 2≤i) (u : i<t) (b : t<3+2*m+3)
    (h : t%2=0) (d : f i=pair) (a₀ : f t=dropD)
    (below : ∀ j, 1≤j → j<t → j≠i → f j=first)
    (above : ∀ j, t<j → j≤3+2*m+3 → f j=pair) :
    inside f right m (header m f 5)=1 := by
  rw [header,above _ (by omega) (by omega),above _ (by omega) (by omega)]
  by_cases y : 3+2*m+1=t
  · rw [y,a₀]
    exact one m l (by omega) (by decide +kernel) d fun j r z=>below j r (by omega)
  rw [above _ (by omega) (by omega)]
  apply two (v:=pair) (accept:=fun s=>s=85) _ _ _ _ _ m l u (by omega)
    (by decide +kernel) d a₀ below (fun j r z=>above j r (by omega))
  · rintro _ rfl;decide +kernel
  · intro _ _ _;omega
  · rintro _ rfl _;decide +kernel
  all_goals intro _ _ _;omega

theorem oddRead (m : Nat) (l : 2≤i) (u : i<t) (b : t<3+2*m+3)
    (h : t%2=1) (d : f i=pair) (a₀ : f t=dropD)
    (below : ∀ j, 1≤j → j<t → j≠i → f j=first)
    (above : ∀ j, t<j → j<3+2*m+3 → f j=behindH)
    (last : f (3+2*m+3)=⟨false,true,false,false⟩) :
    inside f right m (header m f 6)=1 := by
  rw [header,last]
  by_cases y : 3+2*m+2=t
  · rw [y,a₀]
    by_cases v : 3+2*m+1=i
    · rw [v,d]
      exact closedEnd m (by decide +kernel) fun j r z=>below j r (by omega) (by omega)
    rw [below _ (by omega) (by omega) v]
    exact one m l (by omega) (by decide +kernel) d fun j r z=>below j r (by omega)
  rw [above _ (by omega) (by omega),above _ (by omega) (by omega)]
  apply two (v:=behindH) (accept:=fun s=>s=134 ∨ s=538) _ _ _ _ _ m l u (by omega)
    (by decide +kernel) d a₀ below (fun j r z=>above j r (by omega))
  · rintro _ (rfl|rfl) <;> decide +kernel
  · rintro _ (rfl|rfl) _ <;> decide +kernel
  · intro _ _ _;omega
  all_goals rintro _ (rfl|rfl) _ <;> decide +kernel

theorem northRead (m : Nat) (l : 2≤i) (u : i<t) (b : t≤3+2*m+3)
    (step : ∀ z, 1≤z → z≤3+2*m+3 → f z=⟨decide (z≠i),true,false,decide (z≠t)⟩) :
    inside f right m (header m f (if t=3+2*m+3 then 13 else 11))=1 := by
  have atI : f i=pair := by rw [step _ (by omega) (by omega)];simp [pair,show i≠t by omega]
  have atT : f t=notch := by rw [step _ (by omega) (by omega)];simp [notch,show t≠i by omega]
  have rest (j) (lo : 1≤j) (hi : j≤3+2*m+3) (ne : j≠i) (nt : j≠t) : f j=first := by
    rw [step _ lo hi];simp [first,ne,nt]
  have done {x} (h : Final x) (v : 3+2*m<i) : inside f right m x=1 :=
    closedEnd m h fun j a b=>rest j a (by omega) (by omega) (by omega)
  have near {x} (h : CoastPass.One x) (li : i≤3+2*m) (lt : 3+2*m<t) : inside f right m x=1 :=
    one m l li h atI fun j a b g=>rest j a (by omega) g (by omega)
  rw [header]
  by_cases p : t=3+2*m+3
  · rw [ite_eq_left p,←p,atT]
    by_cases q : i=3+2*m+2
    · rw [←q,atI,rest _ (by omega) (by omega) (by omega) (by omega)]
      exact done (by decide +kernel) (by omega)
    rw [rest _ (by omega) (by omega) (by omega) (by omega)]
    by_cases g : i=3+2*m+1
    · rw [←g,atI];exact done (by decide +kernel) (by omega)
    rw [rest _ (by omega) (by omega) (by omega) (by omega)]
    exact near (by decide +kernel) (by omega) (by omega)
  rw [ite_eq_right p,rest _ (by omega) (by omega) (by omega) (by omega)]
  by_cases q : t=3+2*m+2
  · rw [←q,atT]
    by_cases g : i=3+2*m+1
    · rw [←g,atI];exact done (by decide +kernel) (by omega)
    rw [rest _ (by omega) (by omega) (by omega) (by omega)]
    exact near (by decide +kernel) (by omega) (by omega)
  rw [rest _ (by omega) (by omega) (by omega) (by omega)]
  by_cases g : t=3+2*m+1
  · rw [←g,atT];exact near (by decide +kernel) (by omega) (by omega)
  rw [rest _ (by omega) (by omega) (by omega) (by omega)]
  apply two (v:=first) (accept:=fun s=>s=110) _ _ _ _ _ m l u (by omega)
    (by decide +kernel) atI atT
    (fun j y z v=>rest _ y (by omega) v (by omega))
    (fun j y z=>rest _ (by omega) (by omega) (by omega) (by omega))
  · rintro _ rfl;decide +kernel
  all_goals rintro _ rfl _;decide +kernel

#print axioms evenRead
#print axioms oddRead
#print axioms northRead
end
end Current.Wide.Arch.EdgeFifth
