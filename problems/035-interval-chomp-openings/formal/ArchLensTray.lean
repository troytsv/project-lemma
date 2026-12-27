import ArchLensEnds
import ArchLensTests
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000
structure Tray (a c k n j : Nat) (P : Pos) : Prop extends Ready a c P where
  lo : 2≤j
  hi : j<n
  even : j%2=0
  bound : ∀ x, P x → x<4*a+j
  row : ∀ y, 2*a≤y → y<3*a → (P y ↔ y≠2*a+j)
  first : ∀ y, 3*a≤y → y<3*a+k+j+1 → (P y ↔ y<3*a+j)

def pivot (a : Nat) (v : Bool) := 3*a-v.toNat
def board (a c : Nat) (P : Pos) (v : Bool) := cut a c P (pivot a v)
def info (a k : Nat) (P : Pos) (i : Nat) := view P (3*a+k+i) (4*a)
def tag (a k j : Nat) (P : Pos) (v : Bool) (i : Nat) : Tag :=
  if i≤j then if v then .late else .down (info a k P (j+1)).wins
  else if v then .early else .up (info a k P i)
variable {v w : Bool}

theorem pivotRange (v : Bool) : pivot a v=3*a ∨ pivot a v+1=3*a ∨ a=0 := by
  cases v <;>simp [pivot] <;>omega

theorem Tray.pivotOn (s : Size a c k n) (h : Tray a c k n j P) (v : Bool) : P (pivot a v) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.hi;have :=h.lo
  cases v <;>simp only [pivot,Bool.toNat_false,Bool.toNat_true,Nat.sub_zero]
  · exact (h.first _ (by omega) (by omega)).mpr (by omega)
  exact (h.row _ (by omega) (by omega)).mpr (by omega)

theorem Tray.valid (s : Size a c k n) (h : Tray a c k n j P) (v : Bool) :
    Ready a c (board a c P v) ∧ (∀ x, board a c P v x → x<4*a) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.hi
  have :=pivotRange (a:=a) v
  refine ⟨h.toReady.keep s (by omega),?_⟩
  intro x p;have :=h.bound x p.1
  exact Nat.lt_of_not_ge fun z=>p.2 (by unfold D;omega)

theorem Tray.tail (s : Size a c k n) (h : Tray a c k n j P)
    (l : n<i) (r : i≤k) : slot a (board a c P v) i=lit := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.hi
  have :=pivotRange (a:=a) v
  refine slotLit.mpr ⟨fun p=>?_,⟨(h.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩⟩
  have :=(h.first _ (by omega) (by omega)).mp p.1;omega

theorem Tray.tip (s : Size a c k n) (h : Tray a c k n j P) (v : Bool) :
    Profile.tip a (board a c P v)=midTip v := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.lo
  have :=pivotRange (a:=a) v
  have e : board a c P v (2*a):=⟨(h.row _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  have z:¬board a c P v (4*a) := fun t=>Nat.lt_irrefl _ ((h.valid s v).2 _ t)
  unfold Profile.tip midTip
  rw [onB.mpr e,offB.mpr z]
  have b:ink (board a c P v) (3*a)=v:=by
    cases v
    · exact offB.mpr fun p=>p.2 (.inl rfl)
    exact onB.mpr ⟨(h.first _ (by omega) (by omega)).mpr (by omega),by simp [pivot,D];omega⟩
  rw [b]
#print axioms Tray.tip
end Lens
end
end Current.Wide.Arch

