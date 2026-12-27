import CoastPassGuard
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {f : Nat → Joint} {v w : Joint}

abbrev Final (s : Nat) := Tail s ∨ s=108 ∨ s=64 ∨ s=536

theorem closedEnd (m : Nat) (h : Final t) (z : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m t=1 := by
  rcases h with h|rfl|rfl|rfl
  · exact CoastPass.finish m h z
  · exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
      (z 1 (by omega) (by omega)) (fun i l u=>z i (by omega) u)
  all_goals
    cases m with
    | zero =>
      rw [inside,z 3 (by omega) (by omega),z 2 (by omega) (by omega),z 1 (by omega) (by omega)]
      decide +kernel
    | succ m =>
      rw [inside,z _ (by omega) (by omega),z _ (by omega) (by omega)]
      exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
        (z 1 (by omega) (by omega)) (fun i l u=>z i (by omega) (by omega))

theorem one (m : Nat) (l : 2≤i) (u : i≤3+2*m) (h : One t)
    (d : f i=pair) (z : ∀ j, 1≤j → j≤3+2*m → j≠i → f j=first) :
    inside f right m t=1 := by
  by_cases e : i%2=1
  · exact oneGap m (by omega) e u h d z
  induction m generalizing t with
  | zero =>
    obtain rfl : i=2 := by omega
    rw [inside,z 3 (by omega) (by omega) (by omega),d,z 1 (by omega) (by omega) (by omega)]
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  | succ m ih =>
    rw [inside,z (3+2*m+2) (by omega) (by omega) (by omega)]
    by_cases v : 3+2*m+1=i
    · rw [v,d]
      apply CoastPass.finish _ _ (fun j b a=>z j b (by omega) (by omega))
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    rw [z _ (by omega) (by omega) v]
    apply ih (by omega) _ (fun j b a=>z j b (by omega))
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem two {accept : Nat → Prop} {s : Nat}
    (stay : ∀ z, accept z → accept (stride v v z))
    (high : ∀ z, accept z → t%2=1 → One (stride w first z))
    (low : ∀ z, accept z → t%2=0 → One (stride v w z))
    (adj : ∀ z, accept z → t%2=1 → Final (stride w pair z))
    (tiny : ∀ z, accept z → t=3 → doneAt w pair first right z=1)
    (m : Nat) (l : 2≤i) (u : i<t) (b : t≤3+2*m) (h : accept s)
    (d : f i=pair) (a₀ : f t=w)
    (below : ∀ j, 1≤j → j<t → j≠i → f j=first)
    (above : ∀ j, t<j → j≤3+2*m → f j=v) :
    inside f right m s=1 := by
  induction m generalizing s with
  | zero =>
    have th : t=3 := by omega
    have ih : i=2 := by omega
    rw [inside,←th,a₀,←ih,d,below 1 (by omega) (by omega) (by omega)]
    exact tiny _ h th
  | succ m ih =>
    rw [inside]
    by_cases x : 3+2*m+2=t
    · rw [x,a₀]
      by_cases y : 3+2*m+1=i
      · rw [y,d]
        exact closedEnd m (adj _ h (by omega)) fun j r z=>below j r (by omega) (by omega)
      rw [below _ (by omega) (by omega) y]
      exact one m l (by omega) (high _ h (by omega)) d fun j y z=>below j y (by omega)
    rw [above _ (by omega) (by omega)]
    by_cases y : 3+2*m+1=t
    · rw [y,a₀]
      exact one m l (by omega) (low _ h (by omega)) d fun j r z=>below j r (by omega)
    rw [above _ (by omega) (by omega)]
    exact ih (by omega) (stay _ h) (fun j r z=>above j r (by omega))
#print axioms one
#print axioms two
end
end Current.Wide.Arch.EdgeFifth
