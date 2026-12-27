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

theorem hopGreen (r : Nat) : Path key (pg r) (bk r) (green r)
    (double a p i true true) (pg (r+1)) (bk (r+1)) (green (r+1)) := by
  match r with
  | 0 => exact
      (more (key:=key) (z:=633) (y:=589) E51 H51 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=589) (y:=591) E52 H52 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=591) (y:=674) E53 H53 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=674) (y:=696) E54 H54 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=696) (y:=697) E55 H55 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=697) (y:=714) E56 H56 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=714) (y:=891) E57 H57 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=891) (y:=765) E58 H58 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=765) (y:=764) E59 H59 rfl keyT (by decide +kernel) <|
      still
  | 1 => exact
      (more (key:=key) (z:=764) (y:=684) E60 H60 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=684) (y:=679) E61 H61 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=679) (y:=720) E62 H62 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=720) (y:=773) E63 H63 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=773) (y:=774) E64 H64 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=774) (y:=789) E65 H65 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=789) (y:=978) E66 H66 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=978) (y:=788) E67 H67 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=788) (y:=787) E68 H68 rfl keyT (by decide +kernel) <|
      still
  | 2 => exact
      (more (key:=key) (z:=787) (y:=698) E69 H69 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=698) (y:=688) E70 H70 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=688) (y:=726) E71 H71 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=726) (y:=780) E72 H72 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=780) (y:=781) E73 H73 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=781) (y:=796) E74 H74 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=796) (y:=987) E75 H75 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=987) (y:=792) E76 H76 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=792) (y:=791) E77 H77 rfl keyT (by decide +kernel) <|
      still
  | 3 => exact
      (more (key:=key) (z:=791) (y:=702) E78 H78 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=702) (y:=692) E79 H79 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=692) (y:=728) E80 H80 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=728) (y:=784) E81 H81 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=784) (y:=785) E82 H82 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=785) (y:=800) E83 H83 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=800) (y:=993) E84 H84 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=993) (y:=794) E85 H85 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=794) (y:=793) E86 H86 rfl keyT (by decide +kernel) <|
      still
  | _+4 => exact
      (more (key:=key) (z:=793) (y:=702) E87 H87 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=702) (y:=692) E88 H88 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=692) (y:=728) E89 H89 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=728) (y:=784) E90 H90 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=784) (y:=785) E91 H91 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=785) (y:=800) E92 H92 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=800) (y:=993) E93 H93 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=993) (y:=794) E94 H94 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=794) (y:=793) E95 H95 rfl keyT (by decide +kernel) <|
      still

theorem haltGreen (r : Nat) : Path key (pg r) (bk r) (green r) [] P96 B96 7 := by
  match r with
  | 0 => exact leave (key:=key) (z:=633) (y:=7) E51 H51 keySkip (by decide +kernel)
  | 1 => exact leave (key:=key) (z:=764) (y:=7) E60 H60 keySkip (by decide +kernel)
  | 2 => exact leave (key:=key) (z:=787) (y:=7) E69 H69 keySkip (by decide +kernel)
  | 3 => exact leave (key:=key) (z:=791) (y:=7) E78 H78 keySkip (by decide +kernel)
  | _+4 => exact leave (key:=key) (z:=793) (y:=7) E87 H87 keySkip (by decide +kernel)
#print axioms haltGreen
end
end Current.Cove
