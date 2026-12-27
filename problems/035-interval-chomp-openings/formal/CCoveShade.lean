import CCoveRead
import CCoveWatch
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

/- Each row of digits is a state in the checked array of the corresponding
   stage. The five branches represent the four entry states and crossing j. -/
def pg : Nat → Page
 | 0 => P51
 | 1 => P60
 | 2 => P69
 | 3 => P78
 | _+4 => P87
def bk : Nat → Watch.Sheet
 | 0 => B51
 | 1 => B60
 | 2 => B69
 | 3 => B78
 | _+4 => B87
def blue : Nat → Nat
 | 0 => 656 | 1 => 792 | 2 => 815 | 3 => 819 | _+4 => 821
def green : Nat → Nat
 | 0 => 633 | 1 => 764 | 2 => 787 | 3 => 791 | _+4 => 793
def before : Nat → Nat
 | 0 => 621 | 1 => 754 | 2 => 777 | 3 => 781 | _+4 => 783
def after : Nat → Nat
 | 0 => 599 | 1 => 727 | 2 => 750 | 3 => 754 | _+4 => 756
def label (t j i r : Nat) :=
  if t=1 then blue r else if t=2 then green r else if j<i then after r else before r
def lamp (t : Nat) := if t=1 then 6 else if t=2 then 7 else 5

def stroke (a p i : Nat) (b v : Bool) : List Ink :=
  [⟨tagX,i,true⟩,⟨tagW,a+i,b⟩,⟨tagF,2*a-p-3+i,true⟩,⟨tagT,3*a-p-3+i,v⟩]
def double (a p i : Nat) (b v : Bool) : List Ink :=
  stroke a p i b v ++ stroke a p (i+1) true v

theorem lengths : band a p t j i 2 = tile a p t j i ++ tile a p t j (i+1) := by simp [band]
theorem band2 (k : Nat) :
    band a p t j i (k+2) = band a p t j i 2 ++ band a p t j (i+2) k := by
  rw [band,band,lengths,List.append_assoc]
theorem band4 (k : Nat) :
    band a p t j 0 (k+4) = band a p t j 0 4 ++ band a p t j 4 k := by
  simp only [band,List.append_nil,List.append_assoc]
theorem pairs2 (k : Nat) :
    pairs a p i (k+2)=pairs a p i 2 ++ pairs a p (i+2) k := by
  simp only [pairs,List.append_nil,List.append_assoc]
theorem pairs6 (k : Nat) :
    pairs a p 2 (k+6)=pairs a p 2 6 ++ pairs a p 8 k := by
  simp only [pairs,List.append_nil,List.append_assoc]
theorem strip2 (k : Nat) :
    strip a p i (k+2)=strip a p i 2 ++ strip a p (i+2) k := by rfl
theorem strip5 (k : Nat) :
    strip a p n (k+5)=strip a p n 5 ++ strip a p (n+5) k := by rfl
end
end Current.Cove
