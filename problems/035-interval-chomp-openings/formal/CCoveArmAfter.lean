import CCoveShade
import CCoveWatch
import CCoveStep7
import CCoveStep8
import CCoveStep9
import CCoveStep10
import CCoveStep11
import CCoveStep12
import CCoveStep13
import CCoveStep14
import CCoveStep15
import CCoveStep16
import CCoveStep17
import CCoveStep18
import CCoveStep19
import CCoveStep20
import CCoveStep21
import CCoveStep22
import CCoveStep23
import CCoveStep24
import CCoveStep25
import CCoveStep26
import CCoveStep27
import CCoveStep28
import CCoveStep29
import CCoveStep30
import CCoveStep31
import CCoveStep32
import CCoveStep33
import CCoveStep34
import CCoveStep35
import CCoveStep36
import CCoveStep37
import CCoveStep38
import CCoveStep39
import CCoveStep40
import CCoveStep41
import CCoveStep42
import CCoveStep43
import CCoveStep44
import CCoveStep45
import CCoveStep46
import CCoveStep47
import CCoveStep48
import CCoveStep49
import CCoveStep50
import CCoveStep51
set_option maxHeartbeats 1800000
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p i n : Nat}

theorem hopAfter (r : Nat) : Path key (pg r) (bk r) (after r)
    (double a p i true true) (pg (r+1)) (bk (r+1)) (after (r+1)) := by
  match r with
  | 0 => exact
      (more (key:=key) (z:=599) (y:=557) E51 H51 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=557) (y:=559) E52 H52 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=559) (y:=643) E53 H53 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=643) (y:=663) E54 H54 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=663) (y:=658) E55 H55 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=658) (y:=675) E56 H56 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=675) (y:=844) E57 H57 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=844) (y:=723) E58 H58 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=723) (y:=727) E59 H59 rfl keyT (by decide +kernel) <|
      still
  | 1 => exact
      (more (key:=key) (z:=727) (y:=650) E60 H60 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=650) (y:=645) E61 H61 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=645) (y:=688) E62 H62 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=688) (y:=740) E63 H63 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=740) (y:=735) E64 H64 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=735) (y:=750) E65 H65 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=750) (y:=931) E66 H66 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=931) (y:=746) E67 H67 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=750) E68 H68 rfl keyT (by decide +kernel) <|
      still
  | 2 => exact
      (more (key:=key) (z:=750) (y:=664) E69 H69 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=664) (y:=654) E70 H70 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=654) (y:=694) E71 H71 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=694) (y:=747) E72 H72 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=747) (y:=742) E73 H73 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=742) (y:=757) E74 H74 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=757) (y:=940) E75 H75 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=940) (y:=750) E76 H76 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=750) (y:=754) E77 H77 rfl keyT (by decide +kernel) <|
      still
  | 3 => exact
      (more (key:=key) (z:=754) (y:=668) E78 H78 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=668) (y:=658) E79 H79 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=658) (y:=696) E80 H80 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=696) (y:=751) E81 H81 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=751) (y:=746) E82 H82 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=761) E83 H83 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=761) (y:=946) E84 H84 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=946) (y:=752) E85 H85 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=752) (y:=756) E86 H86 rfl keyT (by decide +kernel) <|
      still
  | _+4 => exact
      (more (key:=key) (z:=756) (y:=668) E87 H87 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=668) (y:=658) E88 H88 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=658) (y:=696) E89 H89 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=696) (y:=751) E90 H90 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=751) (y:=746) E91 H91 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=761) E92 H92 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=761) (y:=946) E93 H93 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=946) (y:=752) E94 H94 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=752) (y:=756) E95 H95 rfl keyT (by decide +kernel) <|
      still

theorem haltAfter (r : Nat) : Path key (pg r) (bk r) (after r) [] P96 B96 5 := by
  match r with
  | 0 => exact leave (key:=key) (z:=599) (y:=5) E51 H51 keySkip (by decide +kernel)
  | 1 => exact leave (key:=key) (z:=727) (y:=5) E60 H60 keySkip (by decide +kernel)
  | 2 => exact leave (key:=key) (z:=750) (y:=5) E69 H69 keySkip (by decide +kernel)
  | 3 => exact leave (key:=key) (z:=754) (y:=5) E78 H78 keySkip (by decide +kernel)
  | _+4 => exact leave (key:=key) (z:=756) (y:=5) E87 H87 keySkip (by decide +kernel)
#print axioms haltAfter
end
end Current.Cove
