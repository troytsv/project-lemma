import CoastPassBasis
import CoastPassNorth
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {g : Nat → Slot} {f : Nat → Joint}

theorem fullRun (r : Nat) (v : t=3 ∨ t=12)
    (z : ∀ i, n<i → i≤n+(1+2*r) → g i=Profile.both) :
    outside n g r t=7 := by
  induction r generalizing t with
  | zero =>
    rw [outside,z _ (by omega) (by omega)]
    rcases v with rfl|rfl <;> decide +kernel
  | succ r ih =>
    rw [outside,z _ (by omega) (by omega),z _ (by omega) (by omega)]
    apply ih _ (fun i h b=>z i h (by omega))
    rcases v with rfl|rfl <;> decide +kernel

theorem endRead {w : Joint} (m : Nat)
    (v : (w=lastN ∧ (t=169 ∨ t=173)) ∨ (w=pair ∧ t=132))
    (a₁ : f 1=w) (z : ∀ j, 2≤j → j≤3+2*m → f j=first) :
    inside f right m t=1 := by
  cases m with
  | zero =>
    rw [inside,z 3 (by omega) (by omega),z 2 (by omega) (by omega),a₁]
    rcases v with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  | succ m =>
    rw [inside,z _ (by omega) (by omega),z _ (by omega) (by omega)]
    refine constant (v:=first) ?_ ?_ a₁ fun j a b=>z j a (by omega)
    all_goals rcases v with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem midRead (m : Nat) (lo : 2≤j) (hi : j≤3+2*m)
    (a₁ : f 1=lastN) (d : f j=notch) (z : ∀ t, 2≤t → t≤3+2*m → t≠j → f t=first) :
    inside f right m 174=1 := by
  induction m with
  | zero =>
    rw [inside,a₁]
    by_cases e : j=2
    · subst j;rw [d,z _ (by omega) (by omega) (by omega)];decide +kernel
    rw [show 3=j by omega,d,z _ (by omega) (by omega) (by omega)]
    decide +kernel
  | succ m ih =>
    rw [inside]
    by_cases e : j=3+2*m+2
    · rw [←e,d,z _ (by omega) (by omega) (by omega)]
      exact endRead _ (by decide +kernel) a₁ fun t a b=>z t a (by omega) (by omega)
    rw [z _ (by omega) (by omega) (by omega)]
    by_cases e : j=3+2*m+1
    · rw [←e,d]
      exact endRead _ (by decide +kernel) a₁ fun t a b=>z t a (by omega) (by omega)
    rw [z _ (by omega) (by omega) (by omega),show stride first first 174=174 by decide +kernel]
    exact ih (by omega) fun t a b=>z t a (by omega)

theorem nRead (m : Nat) (lo : 2≤j) (hi : j<3+2*m+3)
    (a₁ : f 1=lastN) (d : f j=notch) (z : ∀ t, 2≤t → t≤3+2*m+3 → t≠j → f t=first) :
    inside f right m (header m f 7)=1 := by
  rw [header,z _ (by omega) (by omega) (by omega)]
  by_cases e : j=3+2*m+2
  · rw [←e,d,z _ (by omega) (by omega) (by omega)]
    exact endRead _ (by decide +kernel) a₁ fun t a b=>z t a (by omega) (by omega)
  rw [z _ (by omega) (by omega) (by omega)]
  by_cases e : j=3+2*m+1
  · rw [←e,d]
    exact endRead _ (by decide +kernel) a₁ fun t a b=>z t a (by omega) (by omega)
  rw [z _ (by omega) (by omega) (by omega),show openAt first first first 7=174 by decide +kernel]
  exact midRead _ lo (by omega) a₁ d fun t a b=>z t a (by omega)
#print axioms fullRun
#print axioms nRead
end
end Screen.DuoPass.EdgeFifth
