import WPeakWord
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem bandBoth (a p i j k : Nat) :
    band a p i (j+k)=band a p i j ++ band a p (i+j) k := by
  induction j generalizing i with
  | zero => simp [band]
  | succ j ih =>
    rw [Nat.succ_add,band,band,ih,show i+1+j=i+(j+1) by omega,List.append_assoc]

theorem pairsBoth (a p i j k : Nat) :
    pairs a p i (j+k)=pairs a p i j ++ pairs a p (i+j) k := by
  induction j generalizing i with
  | zero => simp [pairs]
  | succ j ih =>
    rw [Nat.succ_add,pairs,pairs,ih,show i+1+j=i+(j+1) by omega,List.append_assoc]

theorem stripBoth (a p i j k : Nat) :
    strip a p i (j+k)=strip a p i j ++ strip a p (i+j) k := by
  induction j generalizing i with
  | zero => simp [strip]
  | succ j ih =>
    rw [Nat.succ_add,strip,strip,ih,show i+1+j=i+(j+1) by omega]
    rfl
end
end Current.Wide.Peak

