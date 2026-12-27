import EdgeFifthRead
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {g : Nat → Slot}

theorem skipSecond (r : Nat) (h : t=8 ∨ t=17 ∨ t=9) (p : 0<r)
    (z : ∀ i, n<i → i≤n+(1+2*r) → i≠n+2 → g i=both)
    (d : g (n+2)=lit) :
    outside n g r t = if t=9 then 11 else 13 := by
  induction r generalizing t with
  | zero => omega
  | succ r ih =>
    rw [outside,z _ (by omega) (by omega) (by omega)]
    by_cases e : r=0
    · subst r
      rw [show n+(1+2*0+1)=n+2 by omega,d,outside,z _ (by omega) (by omega) (by omega)]
      rcases h with rfl|rfl|rfl <;> decide +kernel
    rw [z _ (by omega) (by omega) (by omega),ih _ (by omega) (fun i l u=>z i l (by omega))]
    all_goals rcases h with rfl|rfl|rfl <;> decide +kernel

theorem outsideRead (r : Nat) (b : n+(1+2*r)=k)
    (l : 3*n≤k+1) (u : 10≤n) (p : y=k ∨ y+1=k)
    (z : ∀ i, n<i → i<y → i≠j → g i=both)
    (d : g y=dark) (e : y<k → g k=lit)
    (flag : j=n+2 ∨ k≤j) (drop : j=n+2 → g j=lit)
    (choice : y=k ↔ (j=n+2 ∧ t<n ∨ j≠n+2 ∧ t=n)) (v : t≤n) :
    outside n g r 3=if t=n then 13 else 11 := by
  rcases flag with h|h
  · subst j
    cases r with
    | zero => omega
    | succ r =>
      rw [outside]
      by_cases a : y=k
      · rw [ite_eq_right (by omega : t≠n),show n+(1+2*r+2)=y by omega,d,z _ (by omega) (by omega) (by omega),
          skipSecond r (by decide +kernel) (by omega) (fun i a b=>z i a (by omega)) (drop rfl)]
        decide +kernel
      rw [ite_eq_left (by omega : t=n),show n+(1+2*r+2)=k by omega,e (by omega),
        show n+(1+2*r+1)=y by omega,d,
        skipSecond r (by decide +kernel) (by omega) (fun i a b=>z i a (by omega)) (drop rfl)]
      decide +kernel
  rw [northEntry r b l u p (by intro i l u;exact z i l u (by omega)) d e]
  split <;> split <;> omega
#print axioms outsideRead
end
end Current.Wide.Arch.EdgeFifth
