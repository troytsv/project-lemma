import WPeakWord
import WPeakWatch
import WPeakT0
import WPeakT1
import WPeakT2
import WPeakT3
import WPeakT4
import WPeakT5
import WPeakT6
import WPeakT7
import WPeakT8
import WPeakT9
import WPeakT10
import WPeakT12
import WPeakT14
import WPeakT16
set_option maxHeartbeats 3200000
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p i n g j k : Nat}

theorem initialBand : Path key P0 B0 3 (fixed a p ++ band a p 0 3) P39 B39 832 :=
    pitch (key:=key) (b:=true) (z:=3) (y:=5) E0 H0 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=5) (y:=7) E1 H1 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=9) E2 H2 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=9) (y:=16) E3 H3 rfl tagA_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=16) (y:=24) E4 H4 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=24) (y:=27) E5 H5 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=27) (y:=33) E6 H6 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=33) (y:=38) E7 H7 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=38) (y:=58) E8 H8 rfl tagB_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=58) (y:=75) E9 H9 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=75) (y:=77) E10 H10 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=77) (y:=82) E11 H11 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=82) (y:=93) E12 H12 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=93) (y:=143) E13 H13 rfl tagC_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=143) (y:=162) E14 H14 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=162) (y:=164) E15 H15 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=164) (y:=167) E16 H16 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=167) (y:=170) E17 H17 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=170) (y:=195) E18 H18 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=195) (y:=216) E19 H19 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=216) (y:=291) E20 H20 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=291) (y:=328) E21 H21 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=328) (y:=327) E22 H22 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=327) (y:=327) E23 H23 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=327) (y:=327) E24 H24 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=327) (y:=364) E25 H25 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=364) (y:=430) E26 H26 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=430) (y:=555) E27 H27 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=555) (y:=627) E28 H28 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=627) (y:=629) E29 H29 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=629) (y:=629) E30 H30 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=629) (y:=629) E31 H31 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=629) (y:=644) E32 H32 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=644) (y:=748) E33 H33 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=748) (y:=874) E34 H34 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=874) (y:=833) E35 H35 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=833) (y:=832) E36 H36 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=832) (y:=832) E37 H37 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=832) (y:=832) E38 H38 rfl tagU_code (by decide +kernel) <|
      still
#print axioms initialBand
end
end Current.Wide.Peak
