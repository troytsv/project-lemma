import WBaySheets
import WBayT3
import WBayM0
import WBayG0
import WBayG1
import WBayT4
import WBayT5
import WBayT6
import WBayT7
import WBayM1
import WBayT8
import WBayT9
import WBayT10
import WBayT12
import WBayM2
import WBayT14
import WBayT15
import WBayG2
import WBayT17
import WBayM3
import WBayT19
import WBayT21
import WBayT23
import WBayM4
import WBayT25
import WBayT27
import WBayM5
import WBayG3
set_option maxHeartbeats 3200000
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p i n g j k : Nat}

theorem standard : Route P55 B55 Z55 167 (bars a p 0 [true,true,true,true]) (fun P=>early a p P) P67 B67 Z67 1205 :=
    pitch (v₀:=167) (v₁:=216) (b₃:=true) E55 H55 Zbound55 rfl (a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=216) (v₁:=281) (b₃:=true) E56 H56 Zbound56 rfl (2*a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=281) (v₁:=255) (b₃:=true) E57 H57 Zbound57 rfl (2*a-p-3+(0+0)) (by decide +kernel) <|
      pitch (v₀:=255) (v₁:=360) (b₃:=true) E58 H58 Zbound58 rfl (a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=360) (v₁:=451) (b₃:=true) E59 H59 Zbound59 rfl (2*a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=451) (v₁:=580) (b₃:=true) E60 H60 Zbound60 rfl (2*a-p-3+(0+1)) (by decide +kernel) <|
      pitch (v₀:=580) (v₁:=658) (b₃:=true) E61 H61 Zbound61 rfl (a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=658) (v₁:=767) (b₃:=true) E62 H62 Zbound62 rfl (2*a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=767) (v₁:=758) (b₃:=true) E63 H63 Zbound63 rfl (2*a-p-3+(0+2)) (by decide +kernel) <|
      pitch (v₀:=758) (v₁:=957) (b₃:=true) E64 H64 Zbound64 rfl (a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=957) (v₁:=1171) (b₃:=true) E65 H65 Zbound65 rfl (2*a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=1171) (v₁:=1205) (b₃:=true) E66 H66 Zbound66 rfl (2*a-p-3+(0+3)) (by decide +kernel) <|
      Bay.fixed

theorem small42 : Route P55 B55 Z55 167 (bars a p 0 [true,true,false,true]) (fun P=>early a p P ++ rest a p 4 P 0) P102 B102 Z102 1 :=
    pitch (v₀:=167) (v₁:=216) (b₃:=true) E55 H55 Zbound55 rfl (a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=216) (v₁:=281) (b₃:=true) E56 H56 Zbound56 rfl (2*a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=281) (v₁:=255) (b₃:=true) E57 H57 Zbound57 rfl (2*a-p-3+(0+0)) (by decide +kernel) <|
      pitch (v₀:=255) (v₁:=360) (b₃:=true) E58 H58 Zbound58 rfl (a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=360) (v₁:=451) (b₃:=true) E59 H59 Zbound59 rfl (2*a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=451) (v₁:=580) (b₃:=true) E60 H60 Zbound60 rfl (2*a-p-3+(0+1)) (by decide +kernel) <|
      pitch (v₀:=580) (v₁:=658) (b₃:=true) E61 H61 Zbound61 rfl (a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=658) (v₁:=766) (b₃:=false) E62 H62 Zbound62 rfl (2*a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=766) (v₁:=412) (b₃:=true) E63 H63 Zbound63 rfl (2*a-p-3+(0+2)) (by decide +kernel) <|
      pitch (v₀:=412) (v₁:=534) (b₃:=true) E64 H64 Zbound64 rfl (a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=534) (v₁:=580) (b₃:=true) E65 H65 Zbound65 rfl (2*a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=580) (v₁:=454) (b₃:=true) E66 H66 Zbound66 rfl (2*a-p-3+(0+3)) (by decide +kernel) <|
      forkRoute (v₀:=454) (v₁:=1) E67 H67 Zbound67 false (by decide +kernel) <|
      Bay.fixed

theorem small43 : Route P55 B55 Z55 167 (bars a p 0 [true,false,true,true]) (fun P=>early a p P ++ rest a p 4 P 0) P102 B102 Z102 1 :=
    pitch (v₀:=167) (v₁:=216) (b₃:=true) E55 H55 Zbound55 rfl (a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=216) (v₁:=281) (b₃:=true) E56 H56 Zbound56 rfl (2*a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=281) (v₁:=255) (b₃:=true) E57 H57 Zbound57 rfl (2*a-p-3+(0+0)) (by decide +kernel) <|
      pitch (v₀:=255) (v₁:=360) (b₃:=true) E58 H58 Zbound58 rfl (a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=360) (v₁:=450) (b₃:=false) E59 H59 Zbound59 rfl (2*a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=450) (v₁:=578) (b₃:=true) E60 H60 Zbound60 rfl (2*a-p-3+(0+1)) (by decide +kernel) <|
      pitch (v₀:=578) (v₁:=656) (b₃:=true) E61 H61 Zbound61 rfl (a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=656) (v₁:=763) (b₃:=true) E62 H62 Zbound62 rfl (2*a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=763) (v₁:=754) (b₃:=true) E63 H63 Zbound63 rfl (2*a-p-3+(0+2)) (by decide +kernel) <|
      pitch (v₀:=754) (v₁:=953) (b₃:=true) E64 H64 Zbound64 rfl (a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=953) (v₁:=1164) (b₃:=true) E65 H65 Zbound65 rfl (2*a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=1164) (v₁:=454) (b₃:=true) E66 H66 Zbound66 rfl (2*a-p-3+(0+3)) (by decide +kernel) <|
      forkRoute (v₀:=454) (v₁:=1) E67 H67 Zbound67 false (by decide +kernel) <|
      Bay.fixed

theorem small62 : Route P55 B55 Z55 167 (bars a p 0 [true,true,true,true,false,true]) (fun P=>early a p P ++ rest a p 4 P 1) P102 B102 Z102 1 :=
    pitch (v₀:=167) (v₁:=216) (b₃:=true) E55 H55 Zbound55 rfl (a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=216) (v₁:=281) (b₃:=true) E56 H56 Zbound56 rfl (2*a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=281) (v₁:=255) (b₃:=true) E57 H57 Zbound57 rfl (2*a-p-3+(0+0)) (by decide +kernel) <|
      pitch (v₀:=255) (v₁:=360) (b₃:=true) E58 H58 Zbound58 rfl (a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=360) (v₁:=451) (b₃:=true) E59 H59 Zbound59 rfl (2*a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=451) (v₁:=580) (b₃:=true) E60 H60 Zbound60 rfl (2*a-p-3+(0+1)) (by decide +kernel) <|
      pitch (v₀:=580) (v₁:=658) (b₃:=true) E61 H61 Zbound61 rfl (a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=658) (v₁:=767) (b₃:=true) E62 H62 Zbound62 rfl (2*a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=767) (v₁:=758) (b₃:=true) E63 H63 Zbound63 rfl (2*a-p-3+(0+2)) (by decide +kernel) <|
      pitch (v₀:=758) (v₁:=957) (b₃:=true) E64 H64 Zbound64 rfl (a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=957) (v₁:=1171) (b₃:=true) E65 H65 Zbound65 rfl (2*a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=1171) (v₁:=1205) (b₃:=true) E66 H66 Zbound66 rfl (2*a-p-3+(0+3)) (by decide +kernel) <|
      forkRoute (v₀:=1205) (v₁:=1052) E67 H67 Zbound67 true (by decide +kernel) <|
      pitch (v₀:=1052) (v₁:=1140) (b₃:=true) E68 H68 Zbound68 rfl (a+(0+4)) (by decide +kernel) <|
      pitch (v₀:=1140) (v₁:=1245) (b₃:=false) E69 H69 Zbound69 rfl (2*a+(0+4)) (by decide +kernel) <|
      pitch (v₀:=1245) (v₁:=638) (b₃:=true) E70 H70 Zbound70 rfl (2*a-p-3+(0+4)) (by decide +kernel) <|
      pitch (v₀:=638) (v₁:=810) (b₃:=true) E71 H71 Zbound71 rfl (a+(0+5)) (by decide +kernel) <|
      pitch (v₀:=810) (v₁:=883) (b₃:=true) E72 H72 Zbound72 rfl (2*a+(0+5)) (by decide +kernel) <|
      pitch (v₀:=883) (v₁:=587) (b₃:=true) E73 H73 Zbound73 rfl (2*a-p-3+(0+5)) (by decide +kernel) <|
      forkRoute (v₀:=587) (v₁:=1) E74 H74 Zbound74 false (by decide +kernel) <|
      Bay.fixed

theorem small63 : Route P55 B55 Z55 167 (bars a p 0 [true,true,true,false,true,true]) (fun P=>early a p P ++ rest a p 4 P 1) P102 B102 Z102 1 :=
    pitch (v₀:=167) (v₁:=216) (b₃:=true) E55 H55 Zbound55 rfl (a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=216) (v₁:=281) (b₃:=true) E56 H56 Zbound56 rfl (2*a+(0+0)) (by decide +kernel) <|
      pitch (v₀:=281) (v₁:=255) (b₃:=true) E57 H57 Zbound57 rfl (2*a-p-3+(0+0)) (by decide +kernel) <|
      pitch (v₀:=255) (v₁:=360) (b₃:=true) E58 H58 Zbound58 rfl (a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=360) (v₁:=451) (b₃:=true) E59 H59 Zbound59 rfl (2*a+(0+1)) (by decide +kernel) <|
      pitch (v₀:=451) (v₁:=580) (b₃:=true) E60 H60 Zbound60 rfl (2*a-p-3+(0+1)) (by decide +kernel) <|
      pitch (v₀:=580) (v₁:=658) (b₃:=true) E61 H61 Zbound61 rfl (a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=658) (v₁:=767) (b₃:=true) E62 H62 Zbound62 rfl (2*a+(0+2)) (by decide +kernel) <|
      pitch (v₀:=767) (v₁:=758) (b₃:=true) E63 H63 Zbound63 rfl (2*a-p-3+(0+2)) (by decide +kernel) <|
      pitch (v₀:=758) (v₁:=957) (b₃:=true) E64 H64 Zbound64 rfl (a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=957) (v₁:=1157) (b₃:=false) E65 H65 Zbound65 rfl (2*a+(0+3)) (by decide +kernel) <|
      pitch (v₀:=1157) (v₁:=1191) (b₃:=true) E66 H66 Zbound66 rfl (2*a-p-3+(0+3)) (by decide +kernel) <|
      forkRoute (v₀:=1191) (v₁:=1039) E67 H67 Zbound67 true (by decide +kernel) <|
      pitch (v₀:=1039) (v₁:=1127) (b₃:=true) E68 H68 Zbound68 rfl (a+(0+4)) (by decide +kernel) <|
      pitch (v₀:=1127) (v₁:=1245) (b₃:=true) E69 H69 Zbound69 rfl (2*a+(0+4)) (by decide +kernel) <|
      pitch (v₀:=1245) (v₁:=638) (b₃:=true) E70 H70 Zbound70 rfl (2*a-p-3+(0+4)) (by decide +kernel) <|
      pitch (v₀:=638) (v₁:=810) (b₃:=true) E71 H71 Zbound71 rfl (a+(0+5)) (by decide +kernel) <|
      pitch (v₀:=810) (v₁:=883) (b₃:=true) E72 H72 Zbound72 rfl (2*a+(0+5)) (by decide +kernel) <|
      pitch (v₀:=883) (v₁:=587) (b₃:=true) E73 H73 Zbound73 rfl (2*a-p-3+(0+5)) (by decide +kernel) <|
      forkRoute (v₀:=587) (v₁:=1) E74 H74 Zbound74 false (by decide +kernel) <|
      Bay.fixed
#print axioms small63
end
end Current.Wide.Bay
