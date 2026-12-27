import WBaySheets
import WBayT0
import WBayM0
import WBayG0
import WBayT1
import WBayT2
import WBayT3
set_option maxHeartbeats 3200000
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p i n g j k : Nat}

theorem initial : Route P0 B0 Z0 3 (start3 a p ++ longRun a p 3 4) (fun P=>reads p P 0 7) P21 B21 Z21 79 :=
    pitch (v₀:=3) (v₁:=5) (b₃:=true) E0 H0 Zbound0 rfl (p+(0+0)) (by decide +kernel) <|
      pitch (v₀:=5) (v₁:=7) (b₃:=true) E1 H1 Zbound1 rfl (a+p+(0+0)) (by decide +kernel) <|
      pitch (v₀:=7) (v₁:=9) (b₃:=true) E2 H2 Zbound2 rfl (2*a+p+(0+0)) (by decide +kernel) <|
      pitch (v₀:=9) (v₁:=16) (b₃:=true) E3 H3 Zbound3 rfl (p+(0+1)) (by decide +kernel) <|
      pitch (v₀:=16) (v₁:=20) (b₃:=true) E4 H4 Zbound4 rfl (a+p+(0+1)) (by decide +kernel) <|
      pitch (v₀:=20) (v₁:=22) (b₃:=true) E5 H5 Zbound5 rfl (2*a+p+(0+1)) (by decide +kernel) <|
      pitch (v₀:=22) (v₁:=33) (b₃:=true) E6 H6 Zbound6 rfl (p+(0+2)) (by decide +kernel) <|
      pitch (v₀:=33) (v₁:=41) (b₃:=true) E7 H7 Zbound7 rfl (a+p+(0+2)) (by decide +kernel) <|
      pitch (v₀:=41) (v₁:=45) (b₃:=true) E8 H8 Zbound8 rfl (2*a+p+(0+2)) (by decide +kernel) <|
      pitch (v₀:=45) (v₁:=51) (b₃:=true) E9 H9 Zbound9 rfl (p+(0+3)) (by decide +kernel) <|
      pitch (v₀:=51) (v₁:=62) (b₃:=true) E10 H10 Zbound10 rfl (a+p+(0+3)) (by decide +kernel) <|
      pitch (v₀:=62) (v₁:=64) (b₃:=true) E11 H11 Zbound11 rfl (2*a+p+(0+3)) (by decide +kernel) <|
      pitch (v₀:=64) (v₁:=64) (b₃:=true) E12 H12 Zbound12 rfl (p+(0+4)) (by decide +kernel) <|
      pitch (v₀:=64) (v₁:=72) (b₃:=true) E13 H13 Zbound13 rfl (a+p+(0+4)) (by decide +kernel) <|
      pitch (v₀:=72) (v₁:=75) (b₃:=true) E14 H14 Zbound14 rfl (2*a+p+(0+4)) (by decide +kernel) <|
      pitch (v₀:=75) (v₁:=75) (b₃:=true) E15 H15 Zbound15 rfl (p+(0+5)) (by decide +kernel) <|
      pitch (v₀:=75) (v₁:=80) (b₃:=true) E16 H16 Zbound16 rfl (a+p+(0+5)) (by decide +kernel) <|
      pitch (v₀:=80) (v₁:=78) (b₃:=true) E17 H17 Zbound17 rfl (2*a+p+(0+5)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=78) (b₃:=true) E18 H18 Zbound18 rfl (p+(0+6)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=78) (b₃:=true) E19 H19 Zbound19 rfl (a+p+(0+6)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=79) (b₃:=true) E20 H20 Zbound20 rfl (2*a+p+(0+6)) (by decide +kernel) <|
      Bay.fixed

theorem longLap : Route P21 B21 Z21 79 (longRun a p i 2) (fun P=>reads p P i 2) P21 B21 Z21 79 :=
    forkRoute (v₀:=79) (v₁:=79) E21 H21 Zbound21 true (by decide +kernel) <|
      pitch (v₀:=79) (v₁:=79) (b₃:=true) E22 H22 Zbound22 rfl (p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=79) (v₁:=80) (b₃:=true) E23 H23 Zbound23 rfl (a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=80) (v₁:=78) (b₃:=true) E24 H24 Zbound24 rfl (2*a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=78) (b₃:=true) E25 H25 Zbound25 rfl (p+(i+1)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=78) (b₃:=true) E26 H26 Zbound26 rfl (a+p+(i+1)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=79) (b₃:=true) E27 H27 Zbound27 rfl (2*a+p+(i+1)) (by decide +kernel) <|
      Bay.fixed

theorem longOff : Route P21 B21 Z21 79 ([]) (fun _=>[]) P28 B28 Z28 79 :=
    forkRoute (v₀:=79) (v₁:=79) E21 H21 Zbound21 false (by decide +kernel) <|
      Bay.fixed

theorem crossing : Route P28 B28 Z28 79 (longRun a p i 3 ++ shortRun a p n 1) (fun P=>reads p P i 3) P39 B39 Z39 84 :=
    pitch (v₀:=79) (v₁:=79) (b₃:=true) E28 H28 Zbound28 rfl (p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=79) (v₁:=80) (b₃:=true) E29 H29 Zbound29 rfl (a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=80) (v₁:=78) (b₃:=true) E30 H30 Zbound30 rfl (2*a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=78) (b₃:=true) E31 H31 Zbound31 rfl (p+(i+1)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=78) (b₃:=true) E32 H32 Zbound32 rfl (a+p+(i+1)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=79) (b₃:=true) E33 H33 Zbound33 rfl (2*a+p+(i+1)) (by decide +kernel) <|
      pitch (v₀:=79) (v₁:=78) (b₃:=true) E34 H34 Zbound34 rfl (p+(i+2)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=85) (b₃:=true) E35 H35 Zbound35 rfl (a+p+(i+2)) (by decide +kernel) <|
      pitch (v₀:=85) (v₁:=83) (b₃:=true) E36 H36 Zbound36 rfl (2*a+p+(i+2)) (by decide +kernel) <|
      pitch (v₀:=83) (v₁:=83) (b₃:=true) E37 H37 Zbound37 rfl (a+p+(n+0)) (by decide +kernel) <|
      pitch (v₀:=83) (v₁:=84) (b₃:=true) E38 H38 Zbound38 rfl (2*a+p+(n+0)) (by decide +kernel) <|
      Bay.fixed

theorem shortLap : Route P39 B39 Z39 84 (shortRun a p i 2) (fun _=>[]) P39 B39 Z39 84 :=
    forkRoute (v₀:=84) (v₁:=84) E39 H39 Zbound39 true (by decide +kernel) <|
      pitch (v₀:=84) (v₁:=85) (b₃:=true) E40 H40 Zbound40 rfl (a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=85) (v₁:=83) (b₃:=true) E41 H41 Zbound41 rfl (2*a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=83) (v₁:=83) (b₃:=true) E42 H42 Zbound42 rfl (a+p+(i+1)) (by decide +kernel) <|
      pitch (v₀:=83) (v₁:=84) (b₃:=true) E43 H43 Zbound43 rfl (2*a+p+(i+1)) (by decide +kernel) <|
      Bay.fixed

theorem shortOff : Route P39 B39 Z39 84 ([]) (fun _=>[]) P44 B44 Z44 84 :=
    forkRoute (v₀:=84) (v₁:=84) E39 H39 Zbound39 false (by decide +kernel) <|
      Bay.fixed

theorem turn : Route P44 B44 Z44 84 (shortRun a p i 1 ++ bend a p g) (fun P=>headers a P) P55 B55 Z55 167 :=
    pitch (v₀:=84) (v₁:=85) (b₃:=true) E44 H44 Zbound44 rfl (a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=85) (v₁:=82) (b₃:=true) E45 H45 Zbound45 rfl (2*a+p+(i+0)) (by decide +kernel) <|
      pitch (v₀:=82) (v₁:=82) (b₃:=true) E46 H46 Zbound46 rfl (a+p+(g-3+0)) (by decide +kernel) <|
      pitch (v₀:=82) (v₁:=78) (b₃:=true) E47 H47 Zbound47 rfl (2*a+p+(g-3+0)) (by decide +kernel) <|
      pitch (v₀:=78) (v₁:=87) (b₃:=true) E48 H48 Zbound48 rfl (a+p+(g-1)) (by decide +kernel) <|
      pitch (v₀:=87) (v₁:=98) (b₃:=true) E49 H49 Zbound49 rfl (a-3+0) (by decide +kernel) <|
      pitch (v₀:=98) (v₁:=128) (b₃:=true) E50 H50 Zbound50 rfl (2*a-3+0) (by decide +kernel) <|
      pitch (v₀:=128) (v₁:=143) (b₃:=true) E51 H51 Zbound51 rfl (a-3+1) (by decide +kernel) <|
      pitch (v₀:=143) (v₁:=198) (b₃:=true) E52 H52 Zbound52 rfl (2*a-3+1) (by decide +kernel) <|
      pitch (v₀:=198) (v₁:=233) (b₃:=true) E53 H53 Zbound53 rfl (a-3+2) (by decide +kernel) <|
      pitch (v₀:=233) (v₁:=167) (b₃:=true) E54 H54 Zbound54 rfl (2*a-3+2) (by decide +kernel) <|
      Bay.fixed
#print axioms turn
end
end Current.Wide.Bay
