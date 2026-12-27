import ArchCrestZone
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CrestRead
open Profile
variable {g : Nat → Slot} {f : Nat → Joint}
theorem normal (r : Nat) (u : ∀ i, n<i → i≤n+(1+2*r) → g i=lit) :
    outside n g r 3=6 := by
  induction r with
  | zero =>
    rw [outside,u (n+1) (by omega) (by omega)]
    decide +kernel
  | succ r ih =>
    rw [outside,u (n+(1+2*r+2)) (by omega) (by omega),
        u (n+(1+2*r+1)) (by omega) (by omega),show shrink lit lit 3=3 by decide +kernel]
    exact ih fun i l v=>u i l (by omega)

theorem crossed (r : Nat) (u : ∀ i, n<i → i≤n+(1+2*r) → g i=lit) :
    outside n g r 8=5 := by
  induction r with
  | zero =>
    rw [outside,u (n+1) (by omega) (by omega)]
    decide +kernel
  | succ r ih =>
    rw [outside,u (n+(1+2*r+2)) (by omega) (by omega),
        u (n+(1+2*r+1)) (by omega) (by omega),show shrink lit lit 8=8 by decide +kernel]
    exact ih fun i l v=>u i l (by omega)

theorem single (r : Nat) (l : n<j) (v : j≤n+(1+2*r)) (d : g j=dark)
    (u : ∀ i, n<i → i≤n+(1+2*r) → i≠j → g i=lit) :
    outside n g r 3=5 := by
  induction r with
  | zero =>
    rw [outside,show n+1=j by omega,d]
    decide +kernel
  | succ r ih =>
    rw [outside]
    by_cases x : n+(1+2*r+2)=j
    · rw [x,d,u (n+(1+2*r+1)) (by omega) (by omega) (by omega),
          show shrink dark lit 3=8 by decide +kernel]
      exact crossed r fun i b h=>u i b (by omega) (by omega)
    rw [u (n+(1+2*r+2)) (by omega) (by omega) x]
    by_cases y : n+(1+2*r+1)=j
    · rw [y,d,show shrink lit dark 3=8 by decide +kernel]
      exact crossed r fun i b h=>u i b (by omega) (by omega)
    rw [u (n+(1+2*r+1)) (by omega) (by omega) y,show shrink lit lit 3=3 by decide +kernel]
    exact ih (by omega) fun i b h=>u i b (by omega)

theorem endA (m : Nat) (x : f (3+2*m+3)=dropD)
    (u : ∀ i, 1≤i → i<3+2*m+3 → f i=pair) :
    inside f neither m (header m f 6)=1 := by
  rw [header,x,u (3+2*m+2) (by omega) (by omega),u (3+2*m+1) (by omega) (by omega),
      show openAt dropD pair pair 6=119 by decide +kernel]
  exact constant (v:=pair) (w:=pair) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) fun i l h=>u i (by omega) (by omega)

theorem endB (m : Nat) (u : ∀ i, 1≤i → i≤3+2*m+3 → f i=pair) :
    inside f neither m (header m f 5)=1 := by
  rw [header,u (3+2*m+3) (by omega) (by omega),u (3+2*m+2) (by omega) (by omega),
      u (3+2*m+1) (by omega) (by omega),show openAt pair pair pair 5=85 by decide +kernel]
  exact constant (v:=pair) (w:=pair) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) fun i l h=>u i (by omega) (by omega)

theorem endC (m : Nat) (x : f 1=dropD) (u : ∀ i, 2≤i → i≤3+2*m+3 → f i=pair) :
    inside f right m (header m f 5)=1 := by
  rw [header,u (3+2*m+3) (by omega) (by omega),u (3+2*m+2) (by omega) (by omega),
      u (3+2*m+1) (by omega) (by omega),show openAt pair pair pair 5=85 by decide +kernel]
  exact constant (v:=pair) (w:=dropD) (by decide +kernel) (by decide +kernel)
    x fun i l h=>u i l (by omega)
#print axioms single
#print axioms endC
end CrestRead
end
end Current.Wide.Arch

