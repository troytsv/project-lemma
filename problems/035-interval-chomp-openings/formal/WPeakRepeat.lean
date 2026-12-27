import WPeakWord
import WPeakWatch
import WPeakT18
import WPeakT54
import WPeakT104
import WPeakT158
import WPeakT213
import WPeakT20
import WPeakT22
import WPeakT24
import WPeakT26
import WPeakT28
import WPeakT30
import WPeakT32
import WPeakT34
import WPeakT36
import WPeakT39
import WPeakT42
import WPeakT45
import WPeakT48
import WPeakT51
import WPeakT57
import WPeakT60
import WPeakT63
import WPeakT66
import WPeakT69
import WPeakT72
import WPeakT75
import WPeakT78
import WPeakT81
import WPeakT85
import WPeakT89
import WPeakT93
import WPeakT96
import WPeakT100
import WPeakT107
import WPeakT110
import WPeakT113
import WPeakT116
import WPeakT120
import WPeakT124
import WPeakT127
import WPeakT131
import WPeakT134
import WPeakT138
import WPeakT142
import WPeakT146
import WPeakT150
import WPeakT154
import WPeakT161
import WPeakT164
import WPeakT167
import WPeakT170
import WPeakT174
import WPeakT178
import WPeakT182
import WPeakT186
import WPeakT189
import WPeakT193
import WPeakT197
import WPeakT201
import WPeakT205
import WPeakT209
import WPeakT216
import WPeakT219
import WPeakT222
import WPeakT225
import WPeakT229
import WPeakT233
import WPeakT237
import WPeakT241
import WPeakT244
import WPeakT248
import WPeakT252
import WPeakT256
import WPeakT260
import WPeakT264
set_option maxHeartbeats 3200000
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p i n g j k : Nat}
def pg : Nat → Page
 | 0 => P39
 | 1 => P54
 | 2 => P69
 | 3 => P84
 | _+4 => P99

def book : Nat → Watch.Sheet
 | 0 => B39
 | 1 => B54
 | 2 => B69
 | 3 => B84
 | _+4 => B99

def rank : Nat → Nat
 | 0 => 832
 | 1 => 1250
 | 2 => 1372
 | 3 => 1385
 | _+4 => 1389

theorem cap (r : Nat) : Path key (pg r) (book r) (rank r) [] P114 B114 57 := by
  match r with
  | 0 => exact
      leave (key:=key) (z:=832) (y:=57) E39 H39 keySkip (by decide +kernel)
  | 1 => exact
      leave (key:=key) (z:=1250) (y:=57) E54 H54 keySkip (by decide +kernel)
  | 2 => exact
      leave (key:=key) (z:=1372) (y:=57) E69 H69 keySkip (by decide +kernel)
  | 3 => exact
      leave (key:=key) (z:=1385) (y:=57) E84 H84 keySkip (by decide +kernel)
  | _+4 => exact
      leave (key:=key) (z:=1389) (y:=57) E99 H99 keySkip (by decide +kernel)
theorem two (r : Nat) : Path key (pg r) (book r) (rank r) (band a p i 2) (pg (r+1)) (book (r+1)) (rank (r+1)) := by
  match r with
  | 0 => exact
      (more (key:=key) (z:=832) (y:=816) E39 H39 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=816) (y:=843) E40 H40 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=843) (y:=938) E41 H41 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=938) (y:=1040) E42 H42 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1040) (y:=1129) E43 H43 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1129) (y:=1130) E44 H44 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1130) (y:=1130) E45 H45 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1130) (y:=1130) E46 H46 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1130) (y:=1117) E47 H47 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1117) (y:=1299) E48 H48 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1299) (y:=1335) E49 H49 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1335) (y:=1251) E50 H50 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1251) (y:=1250) E51 H51 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1250) (y:=1250) E52 H52 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1250) (y:=1250) E53 H53 rfl tagU_code (by decide +kernel) <|
      still
  | 1 => exact
      (more (key:=key) (z:=1250) (y:=1183) E54 H54 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=1183) (y:=1203) E55 H55 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1203) (y:=1281) E56 H56 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1281) (y:=1250) E57 H57 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1250) (y:=1344) E58 H58 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1344) (y:=1345) E59 H59 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1345) (y:=1345) E60 H60 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1345) (y:=1345) E61 H61 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1345) (y:=1307) E62 H62 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1307) (y:=1581) E63 H63 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1581) (y:=1505) E64 H64 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1505) (y:=1373) E65 H65 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1373) (y:=1372) E66 H66 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1372) (y:=1372) E67 H67 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1372) (y:=1372) E68 H68 rfl tagU_code (by decide +kernel) <|
      still
  | 2 => exact
      (more (key:=key) (z:=1372) (y:=1311) E69 H69 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=1311) (y:=1328) E70 H70 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1328) (y:=1363) E71 H71 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1363) (y:=1291) E72 H72 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1291) (y:=1383) E73 H73 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1383) (y:=1384) E74 H74 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1384) (y:=1384) E75 H75 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1384) (y:=1384) E76 H76 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1384) (y:=1327) E77 H77 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1327) (y:=1615) E78 H78 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1615) (y:=1524) E79 H79 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1524) (y:=1386) E80 H80 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1386) (y:=1385) E81 H81 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1385) (y:=1385) E82 H82 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1385) (y:=1385) E83 H83 rfl tagU_code (by decide +kernel) <|
      still
  | 3 => exact
      (more (key:=key) (z:=1385) (y:=1320) E84 H84 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=1320) (y:=1337) E85 H85 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1337) (y:=1365) E86 H86 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1365) (y:=1295) E87 H87 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1295) (y:=1387) E88 H88 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1387) (y:=1388) E89 H89 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1388) (y:=1388) E90 H90 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1388) (y:=1388) E91 H91 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1388) (y:=1331) E92 H92 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1331) (y:=1623) E93 H93 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1623) (y:=1528) E94 H94 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1528) (y:=1390) E95 H95 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1390) (y:=1389) E96 H96 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1389) (y:=1389) E97 H97 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1389) (y:=1389) E98 H98 rfl tagU_code (by decide +kernel) <|
      still
  | _+4 => exact
      (more (key:=key) (z:=1389) (y:=1324) E99 H99 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=1324) (y:=1341) E100 H100 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1341) (y:=1367) E101 H101 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1367) (y:=1295) E102 H102 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1295) (y:=1387) E103 H103 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1387) (y:=1388) E104 H104 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1388) (y:=1388) E105 H105 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1388) (y:=1388) E106 H106 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1388) (y:=1331) E107 H107 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1331) (y:=1623) E108 H108 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1623) (y:=1528) E109 H109 rfl tagW_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1528) (y:=1390) E110 H110 rfl tagE_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1390) (y:=1389) E111 H111 rfl tagT_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1389) (y:=1389) E112 H112 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1389) (y:=1389) E113 H113 rfl tagU_code (by decide +kernel) <|
      still
#print axioms two
end
end Current.Wide.Peak
