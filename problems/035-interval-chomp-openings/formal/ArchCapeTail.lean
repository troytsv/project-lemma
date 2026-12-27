import ArchCapeZone
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CapeRead
open Profile
variable {g : Nat → Slot} {f : Nat → Joint}
theorem normal (r : Nat) (u : ∀ i, n<i → i≤n+(0+2*r) → g i=lit) :
    outside n g r 3=3 := by
  induction r with
  | zero => rw [outside];decide +kernel
  | succ r ih =>
    rw [outside,u (n+(0+2*r+2)) (by omega) (by omega),
        u (n+(0+2*r+1)) (by omega) (by omega),show shrink lit lit 3=3 by decide +kernel]
    exact ih fun i l v=>u i l (by omega)

theorem crossed (r : Nat) {s : Nat} (v : s=9 ∨ s=12)
    (u : ∀ i, n<i → i≤n+(0+2*r) → g i=both) :
    outside n g r s=s := by
  induction r with
  | zero => rw [outside];rcases v with rfl|rfl <;>decide +kernel
  | succ r ih =>
    have b : shrink both both s=s := by rcases v with rfl|rfl <;>decide +kernel
    rw [outside,u (n+(0+2*r+2)) (by omega) (by omega),
        u (n+(0+2*r+1)) (by omega) (by omega),b]
    exact ih fun i l h=>u i l (by omega)

theorem fullTail (r : Nat) (u : ∀ i, n<i → i≤n+(0+2*(r+1)) → g i=both) :
    outside n g (r+1) 3=12 := by
  rw [outside,u (n+(0+2*r+2)) (by omega) (by omega),
      u (n+(0+2*r+1)) (by omega) (by omega),show shrink both both 3=12 by decide +kernel]
  exact crossed r (.inr rfl) fun i b h=>u i b (by omega)

theorem single (r : Nat) (l : n<j) (v : j≤n+(0+2*r)) (d : g j=dark)
    (e : j%2=n%2) (b : ∀ i, n<i → i<j → g i=both)
    (u : ∀ i, j<i → i≤n+(0+2*r) → g i=lit) :
    outside n g r 3=9 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [outside]
    by_cases x : n+(0+2*r+2)=j
    · rw [x,d,b (n+(0+2*r+1)) (by omega) (by omega),
          show shrink dark both 3=9 by decide +kernel]
      exact crossed r (.inl rfl) fun i p h=>b i p (by omega)
    rw [u (n+(0+2*r+2)) (by omega) (by omega),
        u (n+(0+2*r+1)) (by omega) (by omega),show shrink lit lit 3=3 by decide +kernel]
    exact ih (by omega) fun i p h=>u i p (by omega)

theorem endA (m : Nat) (x : f (3+2*m+4)=lastN)
    (u : ∀ i, 1≤i → i<3+2*m+4 → f i=solid) :
    inside f right m (header m f 12)=1 := by
  rw [header,x,u (3+2*m+3) (by omega) (by omega),u (3+2*m+2) (by omega) (by omega),
      u (3+2*m+1) (by omega) (by omega),show openAt lastN solid solid solid 12=290 by decide +kernel]
  exact constant (v:=solid) (w:=solid) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) fun i l h=>u i (by omega) (by omega)

theorem endB (m : Nat) (u : ∀ i, 1≤i → i≤3+2*m+4 → f i=first) :
    inside f noQ m (header m f 9)=1 := by
  rw [header,u (3+2*m+4) (by omega) (by omega),u (3+2*m+3) (by omega) (by omega),
      u (3+2*m+2) (by omega) (by omega),u (3+2*m+1) (by omega) (by omega),
      show openAt first first first first 9=98 by decide +kernel]
  exact close98 m fun i l h=>u i l (by omega)
#print axioms single
#print axioms endA
end CapeRead
end
end Current.Wide.Arch

