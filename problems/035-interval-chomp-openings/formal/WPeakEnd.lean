import WPeakWord
import WPeakWatch
import WPeakT265
import WPeakT266
set_option maxHeartbeats 3200000
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p i n g j k : Nat}

theorem closeBand : Path key P114 B114 57 (endcap a p ++ pairs a p (p+3) 4) P125 B125 20 :=
    pitch (key:=key) (b:=true) (z:=57) (y:=32) E114 H114 rfl tagX_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=32) (y:=20) E115 H115 rfl tagF_code (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=20) (y:=20) E116 H116 rfl tagZ_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E117 H117 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E118 H118 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E119 H119 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E120 H120 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E121 H121 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E122 H122 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E123 H123 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E124 H124 rfl tagU_code (by decide +kernel) <|
      still

theorem pairLap : Path key P125 B125 20 (pairs a p i 2) P125 B125 20 :=
    (more (key:=key) (z:=20) (y:=20) E125 H125 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E126 H126 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E127 H127 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E128 H128 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=20) E129 H129 rfl tagU_code (by decide +kernel) <|
      still

theorem pairOff : Path key P125 B125 20 ([]) P130 B130 20 :=
    leave (key:=key) (z:=20) (y:=20) E125 H125 keySkip (by decide +kernel)

theorem cross : Path key P130 B130 20 (pairs a p i 3 ++ strip a p n 2) P138 B138 7 :=
    pitch (key:=key) (b:=true) (z:=20) (y:=20) E130 H130 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=20) (y:=18) E131 H131 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=18) (y:=16) E132 H132 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=16) (y:=11) E133 H133 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=11) (y:=7) E134 H134 rfl tagR_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=7) E135 H135 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=7) E136 H136 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=7) E137 H137 rfl tagU_code (by decide +kernel) <|
      still

theorem stripLap : Path key P138 B138 7 (strip a p i 2) P138 B138 7 :=
    (more (key:=key) (z:=7) (y:=7) E138 H138 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=7) (y:=7) E139 H139 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=7) E140 H140 rfl tagU_code (by decide +kernel) <|
      still

theorem stripOff : Path key P138 B138 7 ([]) P141 B141 7 :=
    leave (key:=key) (z:=7) (y:=7) E138 H138 keySkip (by decide +kernel)

theorem lastStrip : Path key P141 B141 7 (strip a p i 3) P144 B144 1 :=
    pitch (key:=key) (b:=true) (z:=7) (y:=7) E141 H141 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=2) E142 H142 rfl tagU_code (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=2) (y:=1) E143 H143 rfl tagU_code (by decide +kernel) <|
      still
#print axioms lastStrip
end
end Current.Wide.Peak
