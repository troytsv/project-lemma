import WBaySheets
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

theorem untouched (h : 2*a+(i+1)<u) :
    band a p u i 2 = bars a p i [true,true] := by
  simp [band,col,bars];omega

theorem clean4 (h : 2*a+(i+3)<u) :
    band a p u i 4 = bars a p i [true,true,true,true] := by
  simp [band,col,bars];omega

theorem hole42 (h : u+2=2*a+i+4) :
    band a p u i 4 = bars a p i [true,true,false,true] := by
  simp [band,col,bars];omega

theorem hole43 (h : u+3=2*a+i+4) :
    band a p u i 4 = bars a p i [true,false,true,true] := by
  simp [band,col,bars];omega

theorem hole62 (h : u+2=2*a+i+6) :
    band a p u i 6 = bars a p i [true,true,true,true,false,true] := by
  simp [band,col,bars];omega

theorem hole63 (h : u+3=2*a+i+6) :
    band a p u i 6 = bars a p i [true,true,true,false,true,true] := by
  simp [band,col,bars];omega
end
end Current.Wide.Bay

