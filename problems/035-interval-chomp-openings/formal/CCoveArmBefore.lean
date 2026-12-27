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

theorem hopBefore (r : Nat) : Path key (pg r) (bk r) (before r)
    (double a p i true false) (pg (r+1)) (bk (r+1)) (before (r+1)) := by
  match r with
  | 0 => exact
      (more (key:=key) (z:=621) (y:=579) E51 H51 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=579) (y:=581) E52 H52 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=581) (y:=662) E53 H53 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=662) (y:=684) E54 H54 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=684) (y:=684) E55 H55 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=684) (y:=701) E56 H56 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=701) (y:=874) E57 H57 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=874) (y:=752) E58 H58 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=752) (y:=754) E59 H59 rfl keyT (by decide +kernel) <|
      still
  | 1 => exact
      (more (key:=key) (z:=754) (y:=674) E60 H60 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=674) (y:=669) E61 H61 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=669) (y:=709) E62 H62 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=709) (y:=762) E63 H63 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=762) (y:=762) E64 H64 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=762) (y:=777) E65 H65 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=777) (y:=962) E66 H66 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=962) (y:=775) E67 H67 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=775) (y:=777) E68 H68 rfl keyT (by decide +kernel) <|
      still
  | 2 => exact
      (more (key:=key) (z:=777) (y:=688) E69 H69 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=688) (y:=678) E70 H70 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=678) (y:=715) E71 H71 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=715) (y:=769) E72 H72 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=769) (y:=769) E73 H73 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=769) (y:=784) E74 H74 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=784) (y:=971) E75 H75 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=971) (y:=779) E76 H76 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=779) (y:=781) E77 H77 rfl keyT (by decide +kernel) <|
      still
  | 3 => exact
      (more (key:=key) (z:=781) (y:=692) E78 H78 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=692) (y:=682) E79 H79 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=682) (y:=717) E80 H80 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=717) (y:=773) E81 H81 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=773) (y:=773) E82 H82 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=773) (y:=788) E83 H83 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=788) (y:=977) E84 H84 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=977) (y:=781) E85 H85 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=781) (y:=783) E86 H86 rfl keyT (by decide +kernel) <|
      still
  | _+4 => exact
      (more (key:=key) (z:=783) (y:=692) E87 H87 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=692) (y:=682) E88 H88 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=682) (y:=717) E89 H89 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=717) (y:=773) E90 H90 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=773) (y:=773) E91 H91 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=773) (y:=788) E92 H92 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=788) (y:=977) E93 H93 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=977) (y:=781) E94 H94 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=781) (y:=783) E95 H95 rfl keyT (by decide +kernel) <|
      still

theorem hopCross (r : Nat) : Path key (pg r) (bk r) (before r)
    (double a p i false true) (pg (r+1)) (bk (r+1)) (after (r+1)) := by
  match r with
  | 0 => exact
      (more (key:=key) (z:=621) (y:=579) E51 H51 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=579) (y:=581) E52 H52 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=581) (y:=648) E53 H53 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=648) (y:=669) E54 H54 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=669) (y:=658) E55 H55 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=658) (y:=675) E56 H56 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=675) (y:=844) E57 H57 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=844) (y:=723) E58 H58 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=723) (y:=727) E59 H59 rfl keyT (by decide +kernel) <|
      still
  | 1 => exact
      (more (key:=key) (z:=754) (y:=674) E60 H60 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=674) (y:=669) E61 H61 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=669) (y:=693) E62 H62 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=693) (y:=746) E63 H63 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=735) E64 H64 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=735) (y:=750) E65 H65 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=750) (y:=931) E66 H66 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=931) (y:=746) E67 H67 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=750) E68 H68 rfl keyT (by decide +kernel) <|
      still
  | 2 => exact
      (more (key:=key) (z:=777) (y:=688) E69 H69 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=688) (y:=678) E70 H70 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=678) (y:=699) E71 H71 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=699) (y:=753) E72 H72 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=753) (y:=742) E73 H73 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=742) (y:=757) E74 H74 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=757) (y:=940) E75 H75 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=940) (y:=750) E76 H76 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=750) (y:=754) E77 H77 rfl keyT (by decide +kernel) <|
      still
  | 3 => exact
      (more (key:=key) (z:=781) (y:=692) E78 H78 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=692) (y:=682) E79 H79 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=682) (y:=701) E80 H80 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=701) (y:=757) E81 H81 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=757) (y:=746) E82 H82 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=761) E83 H83 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=761) (y:=946) E84 H84 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=946) (y:=752) E85 H85 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=752) (y:=756) E86 H86 rfl keyT (by decide +kernel) <|
      still
  | _+4 => exact
      (more (key:=key) (z:=783) (y:=692) E87 H87 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=692) (y:=682) E88 H88 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=false) (z:=682) (y:=701) E89 H89 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=701) (y:=757) E90 H90 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=757) (y:=746) E91 H91 rfl keyT (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=746) (y:=761) E92 H92 rfl keyX (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=761) (y:=946) E93 H93 rfl keyW (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=946) (y:=752) E94 H94 rfl keyF (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=752) (y:=756) E95 H95 rfl keyT (by decide +kernel) <|
      still
#print axioms hopCross
end
end Current.Cove
