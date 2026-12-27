import ArchCapeDefs
import ArchCape
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CapeRead
open Profile Cape CapeWord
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

theorem readTop (a k m s : Nat) :
    run (feed P) (topA a k m) s=header m (joint a k P) s := by rfl

theorem calculate :
    accepts (full a k n r m) 3 P ↔
    inside (joint a k P) (tip a P) m (header m (joint a k P)
      (outside n (slot a P) r 3))=1 := by
  rw [accepts,full,runAppend,runAppend,readInside,readTop,readOutside]
#print axioms calculate
end CapeRead
end
end Current.Wide.Arch



