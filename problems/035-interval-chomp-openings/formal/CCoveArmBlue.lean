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

theorem hopBlue (r : Nat) : Path key (pg r) (bk r) (blue r)
    (double a p i true true) (pg (r+1)) (bk (r+1)) (blue (r+1)) := by
  match r with
  | 0 => exact
      (more (key:=key) (z:=656) (y:=611) E51 H51 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=611) (y:=613) E52 H52 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=613) (y:=701) E53 H53 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=701) (y:=724) E54 H54 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=724) (y:=721) E55 H55 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=721) (y:=738) E56 H56 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=738) (y:=916) E57 H57 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=916) (y:=788) E58 H58 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=788) (y:=792) E59 H59 rfl keyT (by decide +kernel) <|
      still
  | 1 => exact
      (more (key:=key) (z:=792) (y:=710) E60 H60 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=710) (y:=705) E61 H61 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=705) (y:=748) E62 H62 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=748) (y:=801) E63 H63 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=801) (y:=798) E64 H64 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=798) (y:=813) E65 H65 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=813) (y:=1003) E66 H66 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1003) (y:=811) E67 H67 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=811) (y:=815) E68 H68 rfl keyT (by decide +kernel) <|
      still
  | 2 => exact
      (more (key:=key) (z:=815) (y:=724) E69 H69 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=724) (y:=714) E70 H70 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=714) (y:=754) E71 H71 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=754) (y:=808) E72 H72 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=808) (y:=805) E73 H73 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=805) (y:=820) E74 H74 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=820) (y:=1012) E75 H75 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1012) (y:=815) E76 H76 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=815) (y:=819) E77 H77 rfl keyT (by decide +kernel) <|
      still
  | 3 => exact
      (more (key:=key) (z:=819) (y:=728) E78 H78 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=728) (y:=718) E79 H79 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=718) (y:=756) E80 H80 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=756) (y:=812) E81 H81 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=812) (y:=809) E82 H82 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=809) (y:=824) E83 H83 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=824) (y:=1018) E84 H84 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1018) (y:=817) E85 H85 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=817) (y:=821) E86 H86 rfl keyT (by decide +kernel) <|
      still
  | _+4 => exact
      (more (key:=key) (z:=821) (y:=728) E87 H87 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=728) (y:=718) E88 H88 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=718) (y:=756) E89 H89 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=756) (y:=812) E90 H90 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=812) (y:=809) E91 H91 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=809) (y:=824) E92 H92 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=824) (y:=1018) E93 H93 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=1018) (y:=817) E94 H94 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=817) (y:=821) E95 H95 rfl keyT (by decide +kernel) <|
      still

theorem haltBlue (r : Nat) : Path key (pg r) (bk r) (blue r) [] P96 B96 6 := by
  match r with
  | 0 => exact leave (key:=key) (z:=656) (y:=6) E51 H51 keySkip (by decide +kernel)
  | 1 => exact leave (key:=key) (z:=792) (y:=6) E60 H60 keySkip (by decide +kernel)
  | 2 => exact leave (key:=key) (z:=815) (y:=6) E69 H69 keySkip (by decide +kernel)
  | 3 => exact leave (key:=key) (z:=819) (y:=6) E78 H78 keySkip (by decide +kernel)
  | _+4 => exact leave (key:=key) (z:=821) (y:=6) E87 H87 keySkip (by decide +kernel)
#print axioms haltBlue
end
end Current.Cove
