import ArchProfile
import ArchCrest
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CrestRead
open Profile Crest CrestWord
def shrink (u v : Slot) (s : Nat) :=
  hop A4 v.d (hop A3 v.q (hop A2 u.d (hop A1 u.q (hop A0 true (s)))))
def beginAt (u : Slot) (s : Nat) :=
  hop A6 u.d (hop A5 u.q (hop A0 false s))
def outside (n : Nat) (f : Nat → Slot) : Nat → Nat → Nat
  | 0,s => beginAt (f (n+1)) s
  | r+1,s => outside n f r (shrink (f (n+(1+2*r+2))) (f (n+(1+2*r+1))) s)

def openAt (u v t : Joint) (s : Nat) :=
  hop A18 t.u (hop A17 t.h (hop A16 t.d (hop A15 t.q (hop A14 v.u (hop A13 v.h (hop A12 v.d (hop A11 v.q (hop A10 u.u (hop A9 u.h (hop A8 u.d (hop A7 u.q (s))))))))))))
def stride (u v : Joint) (s : Nat) :=
  hop A27 v.u (hop A26 v.h (hop A25 v.d (hop A24 v.q (hop A23 u.u (hop A22 u.h (hop A21 u.d (hop A20 u.q (hop A19 true (s)))))))))
def doneAt (u v t : Joint) (p : Tip) (s : Nat) :=
  hop A42 p.z (hop A41 p.o (hop A40 p.x (hop A39 t.u (hop A38 t.h (hop A37 t.d (hop A36 t.q (hop A35 v.u (hop A34 v.h (hop A33 v.d (hop A32 v.q (hop A31 u.u (hop A30 u.h (hop A29 u.d (hop A28 u.q (hop A19 false s)))))))))))))))
def inside (f : Nat → Joint) (p : Tip) : Nat → Nat → Nat
  | 0,s => doneAt (f 3) (f 2) (f 1) p s
  | m+1,s => inside f p m (stride (f (3+2*m+2)) (f (3+2*m+1)) s)

theorem readOutside (a n r s : Nat) :
    run (feed P) (prefixA a n r) s=outside n (slot a P) r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [prefixA,run,runAppend,ih,outside]
    rfl

theorem readInside (a k m s : Nat) :
    run (feed P) (centerA a k m) s=inside (joint a k P) (tip a P) m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [centerA,run,runAppend,ih,inside]
    rfl

def header (m : Nat) (f : Nat → Joint) (s : Nat) := openAt (f (3+2*m+3)) (f (3+2*m+2)) (f (3+2*m+1)) s

theorem readTop (a k m s : Nat) :
    run (feed P) (topA a k m) s=header m (joint a k P) s := by rfl

theorem calculate :
    accepts (full a k n r m) 3 P ↔
    inside (joint a k P) (tip a P) m (header m (joint a k P)
      (outside n (slot a P) r 3))=1 := by
  rw [accepts,full,runAppend,runAppend,readInside,readTop,readOutside]
#print axioms calculate
end CrestRead
end
end Current.Wide.Arch

