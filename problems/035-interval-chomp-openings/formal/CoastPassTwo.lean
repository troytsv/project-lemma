import CoastPassOne
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable {f : Nat → Joint} {m : Nat}

theorem twoGaps {v w : Joint} {accept : Nat → Prop} {s : Nat}
    (stay : ∀ z, accept z → accept (stride v v z))
    (high : ∀ z, accept z → t%2=1 → One (stride w first z))
    (low : ∀ z, accept z → t%2=0 → One (stride v w z))
    (m : Nat) (l : 3≤i) (e : i%2=1) (u : i<t) (b : t≤3+2*m) (h : accept s)
    (d : f i=pair) (a₀ : f t=w)
    (below : ∀ j, 1≤j → j<t → j≠i → f j=first)
    (above : ∀ j, t<j → j≤3+2*m → f j=v) :
    inside f right m s=1 := by
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    rw [inside]
    by_cases x : 3+2*m+2=t
    · rw [x,a₀,below _ (by omega) (by omega) (by omega)]
      exact oneGap m l e (by omega) (high _ h (by omega)) d
        fun j y z=>below j y (by omega)
    rw [above _ (by omega) (by omega)]
    by_cases y : 3+2*m+1=t
    · rw [y,a₀]
      exact oneGap m l e (by omega) (low _ h (by omega)) d
        fun j r z=>below j r (by omega)
    rw [above _ (by omega) (by omega)]
    exact ih (by omega) (stay _ h) (fun j r z=>above j r (by omega))

theorem readEven (m : Nat) (l : 3≤i) (e : i%2=1) (u : i<t) (b : t<3+2*m+3)
    (h : t%2=0) (d : f i=pair) (a₀ : f t=dropD)
    (below : ∀ j, 1≤j → j<t → j≠i → f j=first)
    (above : ∀ j, t<j → j≤3+2*m+3 → f j=pair) :
    inside f right m (header m f 5)=1 := by
  rw [header,above _ (by omega) (by omega),above _ (by omega) (by omega)]
  by_cases y : 3+2*m+1=t
  · rw [y,a₀]
    exact oneGap m l e (by omega) (by decide +kernel) d
      fun j r z=>below j r (by omega)
  rw [above _ (by omega) (by omega)]
  apply twoGaps (v:=pair) (accept:=fun s=>s=85) _ _ _ m l e u (by omega)
    (by decide +kernel) d a₀ below (fun j r z=>above j r (by omega))
  · rintro _ rfl;decide +kernel
  · intro _ _ _;omega
  rintro _ rfl _;decide +kernel

theorem readOdd (m : Nat) (l : 3≤i) (e : i%2=1) (u : i<t) (b : t<3+2*m+3)
    (h : t%2=1) (d : f i=pair) (a₀ : f t=dropD)
    (below : ∀ j, 1≤j → j<t → j≠i → f j=first)
    (above : ∀ j, t<j → j<3+2*m+3 → f j=behindH)
    (last : f (3+2*m+3)=⟨false,true,false,false⟩) :
    inside f right m (header m f 6)=1 := by
  rw [header,last]
  by_cases y : 3+2*m+2=t
  · rw [y,a₀,below _ (by omega) (by omega) (by omega)]
    exact oneGap m l e (by omega) (by decide +kernel) d
      fun j r z=>below j r (by omega)
  rw [above _ (by omega) (by omega),above _ (by omega) (by omega)]
  apply twoGaps (v:=behindH) (accept:=fun s=>s=134 ∨ s=538) _ _ _ m l e u (by omega)
    (by decide +kernel) d a₀ below (fun j r z=>above j r (by omega))
  · rintro _ (rfl|rfl) <;> decide +kernel
  · rintro _ (rfl|rfl) _ <;> decide +kernel
  intro _ _ _;omega
#print axioms readEven
#print axioms readOdd
end
end Current.Wide.Arch.CoastPass
