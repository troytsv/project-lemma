import ArchQuayCore
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
variable {f : Nat → Slot} {z : Nat}
theorem afterHole (r : Nat) (e : z=10 ∨ z=11) (g : ∀ i, n<i → i≤n+(0+2*r) → f i=both) :
    outside n f r z=10 ∨ outside n f r z=11 := by
  induction r generalizing z with
  | zero => rw [outside];rcases e with rfl|rfl <;>decide +kernel
  | succ r ih =>
    rw [outside,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    exact ih (by rcases e with rfl|rfl <;>decide +kernel) (fun i l w=>g i l (by omega))

theorem hole (r : Nat) (s : z=3 ∨ z=12) (l : n<j) (w : j≤n+(0+2*r)) (d : f j=lit)
    (g : ∀ i, n<i → i≤n+(0+2*r) → i≠j → f i=both) :
    outside n f r z=10 ∨ outside n f r z=11 := by
  induction r generalizing z with
  | zero => omega
  | succ r ih =>
    rw [outside]
    by_cases e : n+(0+2*r+2)=j
    · rw [e,d,g _ (by omega) (by omega) (by omega)]
      exact afterHole r (by rcases s with rfl|rfl <;>decide +kernel)
        (fun i d v=>g _ d (by omega) (by omega))
    by_cases u : n+(0+2*r+1)=j
    · rw [u,d,g _ (by omega) (by omega) (by omega)]
      exact afterHole r (by rcases s with rfl|rfl <;>decide +kernel)
        (fun i d v=>g _ d (by omega) (by omega))
    rw [g _ (by omega) (by omega) e,g _ (by omega) (by omega) u]
    exact ih (by rcases s with rfl|rfl <;>decide +kernel) (by omega)
      (fun i d v b=>g _ d (by omega) b)

theorem flatRun (r : Nat) (s : z=12)
    (g : ∀ i, n<i → i≤n+(0+2*r) → f i=both) : outside n f r z=12 := by
  subst z
  induction r with
  | zero => rw [outside];decide +kernel
  | succ r ih =>
    rw [outside,g _ (by omega) (by omega),g _ (by omega) (by omega),
        show shrink both both 12=12 by decide +kernel]
    exact ih fun i l v=>g _ l (by omega)

theorem uniform (r : Nat) (s : 0<r)
    (g : ∀ i, n<i → i≤n+(0+2*r) → f i=both) : outside n f r 3=12 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [outside,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    exact flatRun r (by decide +kernel) fun i l v=>g _ l (by omega)

theorem uniformInner {g : Nat → Joint} {x y : Joint} {p : Tip}
    (a₀ : stride solid solid z=z) (a₁ : doneAt solid y x p z=1)
    (l : g 1=x) (u : g 2=y) (q : ∀ j, 3≤j → j≤3+2*m → g j=solid) : inside g p m z=1 := by
  induction m with
  | zero => rw [inside,q _ (by omega) (by omega),u,l,a₁]
  | succ m ih =>
    rw [inside,q _ (by omega) (by omega),q _ (by omega) (by omega),a₀]
    exact ih fun i d v=>q _ d (by omega)
#print axioms hole
#print axioms uniform
end Quay
end
end Current.Wide.Arch

