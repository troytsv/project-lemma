import ArchLensSmall
import ArchRelayComplete
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
theorem mirrors (s : Size a c k n) (o : n%2=1) : Mirrors a c k n := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide;have :=s.odd
  obtain ⟨r,l⟩:∃ r,n+(0+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,u⟩:∃ m,3+2*m+4=n := ⟨(n-7)/2,by omega⟩
  intro P j h v
  obtain ⟨z,w⟩:=h.valid s v
  rw [←lowerBoard s (CapeWord.certify l u) z (fun y p=>Nat.le_of_lt (w _ p)),
      calculate,h.test s o l u v]

theorem small (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (p : Room a c b P) (u : 3*a+j≤b) (l : 2≤j) (r : j<n) (t : j%2=0) :
    goodAt a c off P (2*a+j) ↔ square a k j P :=
  smallD s o w (foundation s o) (acceptsAll s o) (mirrors s o) p u l r t
#print axioms mirrors
#print axioms small
end Lens
end
end Current.Wide.Arch

