import ArchRelayData
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CapeRead
open Profile Cape
def shrink (u v : Slot) (s : Nat) :=
  hop A4 v.d (hop A3 v.q (hop A2 u.d (hop A1 u.q (hop A0 true (s)))))
def beginAt (s : Nat) :=
  hop A0 false s
def outside (n : Nat) (f : Nat → Slot) : Nat → Nat → Nat
  | 0,s => beginAt s
  | r+1,s => outside n f r (shrink (f (n+(0+2*r+2))) (f (n+(0+2*r+1))) s)

def openAt (u v t w : Joint) (s : Nat) :=
  hop A20 w.u (hop A19 w.h (hop A18 w.d (hop A17 w.q (hop A16 t.u (hop A15 t.h (hop A14 t.d (hop A13 t.q (hop A12 v.u (hop A11 v.h (hop A10 v.d (hop A9 v.q (hop A8 u.u (hop A7 u.h (hop A6 u.d (hop A5 u.q (s))))))))))))))))
def stride (u v : Joint) (s : Nat) :=
  hop A29 v.u (hop A28 v.h (hop A27 v.d (hop A26 v.q (hop A25 u.u (hop A24 u.h (hop A23 u.d (hop A22 u.q (hop A21 true (s)))))))))
def doneAt (u v t : Joint) (p : Tip) (s : Nat) :=
  hop A44 p.z (hop A43 p.o (hop A42 p.x (hop A41 t.u (hop A40 t.h (hop A39 t.d (hop A38 t.q (hop A37 v.u (hop A36 v.h (hop A35 v.d (hop A34 v.q (hop A33 u.u (hop A32 u.h (hop A31 u.d (hop A30 u.q (hop A21 false s)))))))))))))))
def inside (f : Nat → Joint) (p : Tip) : Nat → Nat → Nat
  | 0,s => doneAt (f 3) (f 2) (f 1) p s
  | m+1,s => inside f p m (stride (f (3+2*m+2)) (f (3+2*m+1)) s)

def header (m : Nat) (f : Nat → Joint) (s : Nat) := openAt (f (3+2*m+4)) (f (3+2*m+3)) (f (3+2*m+2)) (f (3+2*m+1)) s
end CapeRead
end
end Current.Wide.Arch

