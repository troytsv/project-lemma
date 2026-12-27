import CCoveShade
import CCoveWatch
import CCoveStep52
import CCoveStep0
import CCoveStep1
import CCoveStep2
import CCoveStep3
import CCoveStep4
import CCoveStep5
import CCoveStep6
set_option maxHeartbeats 1800000
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p i n : Nat}

theorem tip0 : Path key P96 B96 5 (extra a 0) P98 B98 1 :=
    pitch (key:=key) (b:=false) (z:=5) (y:=3) E96 H96 rfl keyI (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=3) (y:=1) E97 H97 rfl keyJ (by decide +kernel) <|
      still

theorem startCross : Path key P29 B29 36 (fence a p 0 ++ band a p 0 2 0 4) P51 B51 599 :=
    pitch (key:=key) (b:=false) (z:=36) (y:=52) E29 H29 rfl keyA (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=52) (y:=63) E30 H30 rfl keyD (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=63) (y:=82) E31 H31 rfl keyB (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=82) (y:=84) E32 H32 rfl keyG (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=84) (y:=125) E33 H33 rfl keyC (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=125) (y:=130) E34 H34 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=130) (y:=146) E35 H35 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=146) (y:=212) E36 H36 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=212) (y:=215) E37 H37 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=215) (y:=217) E38 H38 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=217) (y:=235) E39 H39 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=235) (y:=333) E40 H40 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=333) (y:=342) E41 H41 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=342) (y:=344) E42 H42 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=344) (y:=353) E43 H43 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=353) (y:=427) E44 H44 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=427) (y:=477) E45 H45 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=477) (y:=461) E46 H46 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=461) (y:=475) E47 H47 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=475) (y:=629) E48 H48 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=629) (y:=595) E49 H49 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=595) (y:=599) E50 H50 rfl keyT (by decide +kernel) <|
      still

theorem startWait : Path key P29 B29 36 (fence a p 0 ++ band a p 0 4 0 4) P51 B51 621 :=
    pitch (key:=key) (b:=false) (z:=36) (y:=52) E29 H29 rfl keyA (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=52) (y:=63) E30 H30 rfl keyD (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=63) (y:=82) E31 H31 rfl keyB (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=82) (y:=84) E32 H32 rfl keyG (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=84) (y:=125) E33 H33 rfl keyC (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=125) (y:=130) E34 H34 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=130) (y:=146) E35 H35 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=146) (y:=212) E36 H36 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=212) (y:=215) E37 H37 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=215) (y:=217) E38 H38 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=217) (y:=235) E39 H39 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=235) (y:=333) E40 H40 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=333) (y:=342) E41 H41 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=342) (y:=344) E42 H42 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=344) (y:=353) E43 H43 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=353) (y:=428) E44 H44 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=428) (y:=478) E45 H45 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=478) (y:=481) E46 H46 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=481) (y:=495) E47 H47 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=495) (y:=653) E48 H48 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=653) (y:=618) E49 H49 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=618) (y:=621) E50 H50 rfl keyT (by decide +kernel) <|
      still

theorem tip1 : Path key P96 B96 6 (extra a 1) P98 B98 1 :=
    pitch (key:=key) (b:=true) (z:=6) (y:=2) E96 H96 rfl keyI (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=2) (y:=1) E97 H97 rfl keyJ (by decide +kernel) <|
      still

theorem start1 : Path key P29 B29 36 (fence a p 1 ++ band a p 1 0 0 4) P51 B51 656 :=
    pitch (key:=key) (b:=true) (z:=36) (y:=53) E29 H29 rfl keyA (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=53) (y:=65) E30 H30 rfl keyD (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=65) (y:=85) E31 H31 rfl keyB (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=85) (y:=88) E32 H32 rfl keyG (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=88) (y:=130) E33 H33 rfl keyC (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=130) (y:=138) E34 H34 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=138) (y:=154) E35 H35 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=154) (y:=224) E36 H36 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=224) (y:=228) E37 H37 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=228) (y:=234) E38 H38 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=234) (y:=252) E39 H39 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=252) (y:=354) E40 H40 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=354) (y:=367) E41 H41 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=367) (y:=371) E42 H42 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=371) (y:=380) E43 H43 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=380) (y:=461) E44 H44 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=461) (y:=510) E45 H45 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=510) (y:=510) E46 H46 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=510) (y:=524) E47 H47 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=524) (y:=689) E48 H48 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=689) (y:=652) E49 H49 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=652) (y:=656) E50 H50 rfl keyT (by decide +kernel) <|
      still

theorem tip2 : Path key P96 B96 7 (extra a 2) P98 B98 1 :=
    pitch (key:=key) (b:=true) (z:=7) (y:=3) E96 H96 rfl keyI (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=3) (y:=1) E97 H97 rfl keyJ (by decide +kernel) <|
      still

theorem start2 : Path key P29 B29 36 (fence a p 2 ++ band a p 2 0 0 4) P51 B51 633 :=
    pitch (key:=key) (b:=true) (z:=36) (y:=53) E29 H29 rfl keyA (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=53) (y:=65) E30 H30 rfl keyD (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=65) (y:=84) E31 H31 rfl keyB (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=84) (y:=86) E32 H32 rfl keyG (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=86) (y:=127) E33 H33 rfl keyC (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=127) (y:=134) E34 H34 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=134) (y:=150) E35 H35 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=150) (y:=218) E36 H36 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=218) (y:=222) E37 H37 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=222) (y:=226) E38 H38 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=226) (y:=244) E39 H39 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=244) (y:=344) E40 H40 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=344) (y:=355) E41 H41 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=355) (y:=354) E42 H42 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=354) (y:=363) E43 H43 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=363) (y:=440) E44 H44 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=440) (y:=490) E45 H45 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=490) (y:=494) E46 H46 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=494) (y:=508) E47 H47 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=508) (y:=669) E48 H48 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=669) (y:=634) E49 H49 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=634) (y:=633) E50 H50 rfl keyT (by decide +kernel) <|
      still
#print axioms startWait
end
end Current.Cove
