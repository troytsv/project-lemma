import EightHeadFrostBoard
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

theorem trim_le (y i m r:Nat) : trim y i m r ≤ m:= by
  induction r generalizing m with
  | zero=>exact Nat.le_refl _
  | succ r ih=>
    rw [trim];apply Nat.le_trans (ih _)
    dsimp only;split;exact Nat.sub_le ..;exact Nat.le_refl _

variable (lo:31≤a) (hy:y=2∨y=4) (f:Fibre a y P m w)
include lo hy f

theorem toSlot (l:i<12+y) (b:m.testBit i) :
    Fibre a y (cut a 8 P (slot a y i)) (childF y i m) (tail y i w):=by
  have t:=slot_bound lo l
  refine ⟨fun q=>f.hole q.1,?_,fun z q=>f.cap z q.1,
    Nat.lt_of_le_of_lt (Nat.le_trans (trim_le ..) (Nat.sub_le ..)) f.ms,?_,tail_small f.ws,?_⟩
  · intro z u v
    exact ⟨f.core _ u v,by unfold D slot;split <;>split <;>omega⟩
  · intro j u; rw [childF_iff b (by omega),f.read _ u,cut,slot_rel lo hy l u]
  intro j u;rw [upper_rel lo hy l u,f.high _ u,cut]

omit hy in
theorem toUpper (u:j<7) (b:w.testBit j):
    Fibre a y (cut a 8 P (upper a y j)) m (w-2^j):=by
  refine ⟨fun q=>f.hole q.1,?_,fun z q=>f.cap z q.1,f.ms,?_,
    Nat.lt_of_le_of_lt (Nat.sub_le ..) f.ws,?_⟩
  · intro z i t;exact ⟨f.core _ i t,by unfold D upper;omega⟩
  · intro i l;rw [f.read i l,cut,and_iff_left (by have:=slot_bound lo l;unfold D upper;omega)]
  intro k l
  rw [erase b,f.high _ l,cut]
  apply and_congr_right;intro _;unfold D upper;omega
end
end Interval.Eight.Frost
