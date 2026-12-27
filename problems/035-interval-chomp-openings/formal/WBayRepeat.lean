import WBaySheets
import WBayT14
import WBayM2
import WBayG1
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
import WBayT29
import WBayT31
import WBayM6
import WBayT33
import WBayT35
import WBayM7
import WBayT37
import WBayT40
import WBayM8
import WBayG4
import WBayT42
import WBayT44
import WBayM9
import WBayT46
import WBayT48
import WBayM10
import WBayT50
import WBayG5
import WBayT52
import WBayM11
import WBayT55
import WBayT57
import WBayM12
import WBayT59
import WBayT61
import WBayM13
import WBayG6
import WBayT63
import WBayT65
import WBayM14
import WBayT67
import WBayT70
import WBayM15
import WBayT72
import WBayG7
import WBayT74
import WBayM16
import WBayT76
import WBayT78
import WBayM17
import WBayT80
import WBayT82
import WBayM18
import WBayT85
import WBayG8
set_option maxHeartbeats 3200000
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p i n g j k : Nat}
def pg : Nat → Page
 | 0 => P67
 | 1 => P74
 | 2 => P81
 | 3 => P88
 | _+4 => P95

def book : Nat → Lens.Table
 | 0 => B67
 | 1 => B74
 | 2 => B81
 | 3 => B88
 | _+4 => B95

def gate : Nat → Gate
 | 0 => Z67
 | 1 => Z74
 | 2 => Z81
 | 3 => Z88
 | _+4 => Z95

def rank : Nat → Nat
 | 0 => 1205
 | 1 => 1489
 | 2 => 1552
 | 3 => 1563
 | _+4 => 1567

theorem pair (r : Nat) : Route (pg r) (book r) (gate r) (rank r) (bars a p (2*r+4) [true,true]) (two a p (2*r+4)) (pg (r+1)) (book (r+1)) (gate (r+1)) (rank (r+1)) := by
  match r with
  | 0 => exact
      forkRoute (v₀:=1205) (v₁:=1052) E67 H67 Zbound67 true (by decide +kernel) <|
      pitch (v₀:=1052) (v₁:=1140) (b₃:=true) E68 H68 Zbound68 rfl (a+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1140) (v₁:=1244) (b₃:=true) E69 H69 Zbound69 rfl (2*a+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1244) (v₁:=1161) (b₃:=true) E70 H70 Zbound70 rfl (2*a-p-3+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1161) (v₁:=1398) (b₃:=true) E71 H71 Zbound71 rfl (a+(4+1)) (by decide +kernel) <|
      pitch (v₀:=1398) (v₁:=1693) (b₃:=true) E72 H72 Zbound72 rfl (2*a+(4+1)) (by decide +kernel) <|
      pitch (v₀:=1693) (v₁:=1489) (b₃:=true) E73 H73 Zbound73 rfl (2*a-p-3+(4+1)) (by decide +kernel) <|
      Bay.fixed
  | 1 => exact
      forkRoute (v₀:=1489) (v₁:=1241) E74 H74 Zbound74 true (by decide +kernel) <|
      pitch (v₀:=1241) (v₁:=1299) (b₃:=true) E75 H75 Zbound75 rfl (a+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1299) (v₁:=1387) (b₃:=true) E76 H76 Zbound76 rfl (2*a+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1387) (v₁:=1287) (b₃:=true) E77 H77 Zbound77 rfl (2*a-p-3+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1287) (v₁:=1545) (b₃:=true) E78 H78 Zbound78 rfl (a+(6+1)) (by decide +kernel) <|
      pitch (v₀:=1545) (v₁:=1844) (b₃:=true) E79 H79 Zbound79 rfl (2*a+(6+1)) (by decide +kernel) <|
      pitch (v₀:=1844) (v₁:=1552) (b₃:=true) E80 H80 Zbound80 rfl (2*a-p-3+(6+1)) (by decide +kernel) <|
      Bay.fixed
  | 2 => exact
      forkRoute (v₀:=1552) (v₁:=1278) E81 H81 Zbound81 true (by decide +kernel) <|
      pitch (v₀:=1278) (v₁:=1330) (b₃:=true) E82 H82 Zbound82 rfl (a+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1420) (b₃:=true) E83 H83 Zbound83 rfl (2*a+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1420) (v₁:=1300) (b₃:=true) E84 H84 Zbound84 rfl (2*a-p-3+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1300) (v₁:=1565) (b₃:=true) E85 H85 Zbound85 rfl (a+(8+1)) (by decide +kernel) <|
      pitch (v₀:=1565) (v₁:=1865) (b₃:=true) E86 H86 Zbound86 rfl (2*a+(8+1)) (by decide +kernel) <|
      pitch (v₀:=1865) (v₁:=1563) (b₃:=true) E87 H87 Zbound87 rfl (2*a-p-3+(8+1)) (by decide +kernel) <|
      Bay.fixed
  | 3 => exact
      forkRoute (v₀:=1563) (v₁:=1285) E88 H88 Zbound88 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E89 H89 Zbound89 rfl (a+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1423) (b₃:=true) E90 H90 Zbound90 rfl (2*a+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1423) (v₁:=1306) (b₃:=true) E91 H91 Zbound91 rfl (2*a-p-3+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1306) (v₁:=1575) (b₃:=true) E92 H92 Zbound92 rfl (a+(10+1)) (by decide +kernel) <|
      pitch (v₀:=1575) (v₁:=1875) (b₃:=true) E93 H93 Zbound93 rfl (2*a+(10+1)) (by decide +kernel) <|
      pitch (v₀:=1875) (v₁:=1567) (b₃:=true) E94 H94 Zbound94 rfl (2*a-p-3+(10+1)) (by decide +kernel) <|
      Bay.fixed
  | m+4 => exact
      forkRoute (v₀:=1567) (v₁:=1285) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E96 H96 Zbound96 rfl (a+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1423) (b₃:=true) E97 H97 Zbound97 rfl (2*a+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1423) (v₁:=1306) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1306) (v₁:=1575) (b₃:=true) E99 H99 Zbound99 rfl (a+(2*(m+4)+4+1)) (by decide +kernel) <|
      pitch (v₀:=1575) (v₁:=1875) (b₃:=true) E100 H100 Zbound100 rfl (2*a+(2*(m+4)+4+1)) (by decide +kernel) <|
      pitch (v₀:=1875) (v₁:=1567) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(2*(m+4)+4+1)) (by decide +kernel) <|
      Bay.fixed
theorem last2 (r : Nat) : Route (pg r) (book r) (gate r) (rank r) (bars a p (2*r+4) [true,true,false,true]) (four a p (2*r+4)) P102 B102 Z102 1 := by
  match r with
  | 0 => exact
      forkRoute (v₀:=1205) (v₁:=1052) E67 H67 Zbound67 true (by decide +kernel) <|
      pitch (v₀:=1052) (v₁:=1140) (b₃:=true) E68 H68 Zbound68 rfl (a+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1140) (v₁:=1244) (b₃:=true) E69 H69 Zbound69 rfl (2*a+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1244) (v₁:=1161) (b₃:=true) E70 H70 Zbound70 rfl (2*a-p-3+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1161) (v₁:=1398) (b₃:=true) E71 H71 Zbound71 rfl (a+(4+1)) (by decide +kernel) <|
      pitch (v₀:=1398) (v₁:=1693) (b₃:=true) E72 H72 Zbound72 rfl (2*a+(4+1)) (by decide +kernel) <|
      pitch (v₀:=1693) (v₁:=1489) (b₃:=true) E73 H73 Zbound73 rfl (2*a-p-3+(4+1)) (by decide +kernel) <|
      forkRoute (v₀:=1489) (v₁:=1241) E74 H74 Zbound74 true (by decide +kernel) <|
      pitch (v₀:=1241) (v₁:=1299) (b₃:=true) E75 H75 Zbound75 rfl (a+(4+2)) (by decide +kernel) <|
      pitch (v₀:=1299) (v₁:=1388) (b₃:=false) E76 H76 Zbound76 rfl (2*a+(4+2)) (by decide +kernel) <|
      pitch (v₀:=1388) (v₁:=702) (b₃:=true) E77 H77 Zbound77 rfl (2*a-p-3+(4+2)) (by decide +kernel) <|
      pitch (v₀:=702) (v₁:=884) (b₃:=true) E78 H78 Zbound78 rfl (a+(4+3)) (by decide +kernel) <|
      pitch (v₀:=884) (v₁:=943) (b₃:=true) E79 H79 Zbound79 rfl (2*a+(4+3)) (by decide +kernel) <|
      pitch (v₀:=943) (v₁:=610) (b₃:=true) E80 H80 Zbound80 rfl (2*a-p-3+(4+3)) (by decide +kernel) <|
      forkRoute (v₀:=610) (v₁:=1) E81 H81 Zbound81 false (by decide +kernel) <|
      Bay.fixed
  | 1 => exact
      forkRoute (v₀:=1489) (v₁:=1241) E74 H74 Zbound74 true (by decide +kernel) <|
      pitch (v₀:=1241) (v₁:=1299) (b₃:=true) E75 H75 Zbound75 rfl (a+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1299) (v₁:=1387) (b₃:=true) E76 H76 Zbound76 rfl (2*a+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1387) (v₁:=1287) (b₃:=true) E77 H77 Zbound77 rfl (2*a-p-3+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1287) (v₁:=1545) (b₃:=true) E78 H78 Zbound78 rfl (a+(6+1)) (by decide +kernel) <|
      pitch (v₀:=1545) (v₁:=1844) (b₃:=true) E79 H79 Zbound79 rfl (2*a+(6+1)) (by decide +kernel) <|
      pitch (v₀:=1844) (v₁:=1552) (b₃:=true) E80 H80 Zbound80 rfl (2*a-p-3+(6+1)) (by decide +kernel) <|
      forkRoute (v₀:=1552) (v₁:=1278) E81 H81 Zbound81 true (by decide +kernel) <|
      pitch (v₀:=1278) (v₁:=1330) (b₃:=true) E82 H82 Zbound82 rfl (a+(6+2)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1421) (b₃:=false) E83 H83 Zbound83 rfl (2*a+(6+2)) (by decide +kernel) <|
      pitch (v₀:=1421) (v₁:=713) (b₃:=true) E84 H84 Zbound84 rfl (2*a-p-3+(6+2)) (by decide +kernel) <|
      pitch (v₀:=713) (v₁:=898) (b₃:=true) E85 H85 Zbound85 rfl (a+(6+3)) (by decide +kernel) <|
      pitch (v₀:=898) (v₁:=955) (b₃:=true) E86 H86 Zbound86 rfl (2*a+(6+3)) (by decide +kernel) <|
      pitch (v₀:=955) (v₁:=615) (b₃:=true) E87 H87 Zbound87 rfl (2*a-p-3+(6+3)) (by decide +kernel) <|
      forkRoute (v₀:=615) (v₁:=1) E88 H88 Zbound88 false (by decide +kernel) <|
      Bay.fixed
  | 2 => exact
      forkRoute (v₀:=1552) (v₁:=1278) E81 H81 Zbound81 true (by decide +kernel) <|
      pitch (v₀:=1278) (v₁:=1330) (b₃:=true) E82 H82 Zbound82 rfl (a+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1420) (b₃:=true) E83 H83 Zbound83 rfl (2*a+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1420) (v₁:=1300) (b₃:=true) E84 H84 Zbound84 rfl (2*a-p-3+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1300) (v₁:=1565) (b₃:=true) E85 H85 Zbound85 rfl (a+(8+1)) (by decide +kernel) <|
      pitch (v₀:=1565) (v₁:=1865) (b₃:=true) E86 H86 Zbound86 rfl (2*a+(8+1)) (by decide +kernel) <|
      pitch (v₀:=1865) (v₁:=1563) (b₃:=true) E87 H87 Zbound87 rfl (2*a-p-3+(8+1)) (by decide +kernel) <|
      forkRoute (v₀:=1563) (v₁:=1285) E88 H88 Zbound88 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E89 H89 Zbound89 rfl (a+(8+2)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1424) (b₃:=false) E90 H90 Zbound90 rfl (2*a+(8+2)) (by decide +kernel) <|
      pitch (v₀:=1424) (v₁:=715) (b₃:=true) E91 H91 Zbound91 rfl (2*a-p-3+(8+2)) (by decide +kernel) <|
      pitch (v₀:=715) (v₁:=902) (b₃:=true) E92 H92 Zbound92 rfl (a+(8+3)) (by decide +kernel) <|
      pitch (v₀:=902) (v₁:=959) (b₃:=true) E93 H93 Zbound93 rfl (2*a+(8+3)) (by decide +kernel) <|
      pitch (v₀:=959) (v₁:=617) (b₃:=true) E94 H94 Zbound94 rfl (2*a-p-3+(8+3)) (by decide +kernel) <|
      forkRoute (v₀:=617) (v₁:=1) E95 H95 Zbound95 false (by decide +kernel) <|
      Bay.fixed
  | 3 => exact
      forkRoute (v₀:=1563) (v₁:=1285) E88 H88 Zbound88 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E89 H89 Zbound89 rfl (a+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1423) (b₃:=true) E90 H90 Zbound90 rfl (2*a+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1423) (v₁:=1306) (b₃:=true) E91 H91 Zbound91 rfl (2*a-p-3+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1306) (v₁:=1575) (b₃:=true) E92 H92 Zbound92 rfl (a+(10+1)) (by decide +kernel) <|
      pitch (v₀:=1575) (v₁:=1875) (b₃:=true) E93 H93 Zbound93 rfl (2*a+(10+1)) (by decide +kernel) <|
      pitch (v₀:=1875) (v₁:=1567) (b₃:=true) E94 H94 Zbound94 rfl (2*a-p-3+(10+1)) (by decide +kernel) <|
      forkRoute (v₀:=1567) (v₁:=1285) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E96 H96 Zbound96 rfl (a+(10+2)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1424) (b₃:=false) E97 H97 Zbound97 rfl (2*a+(10+2)) (by decide +kernel) <|
      pitch (v₀:=1424) (v₁:=715) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(10+2)) (by decide +kernel) <|
      pitch (v₀:=715) (v₁:=902) (b₃:=true) E99 H99 Zbound99 rfl (a+(10+3)) (by decide +kernel) <|
      pitch (v₀:=902) (v₁:=959) (b₃:=true) E100 H100 Zbound100 rfl (2*a+(10+3)) (by decide +kernel) <|
      pitch (v₀:=959) (v₁:=617) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(10+3)) (by decide +kernel) <|
      forkRoute (v₀:=617) (v₁:=1) E95 H95 Zbound95 false (by decide +kernel) <|
      Bay.fixed
  | m+4 => exact
      forkRoute (v₀:=1567) (v₁:=1285) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E96 H96 Zbound96 rfl (a+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1423) (b₃:=true) E97 H97 Zbound97 rfl (2*a+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1423) (v₁:=1306) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1306) (v₁:=1575) (b₃:=true) E99 H99 Zbound99 rfl (a+(2*(m+4)+4+1)) (by decide +kernel) <|
      pitch (v₀:=1575) (v₁:=1875) (b₃:=true) E100 H100 Zbound100 rfl (2*a+(2*(m+4)+4+1)) (by decide +kernel) <|
      pitch (v₀:=1875) (v₁:=1567) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(2*(m+4)+4+1)) (by decide +kernel) <|
      forkRoute (v₀:=1567) (v₁:=1285) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E96 H96 Zbound96 rfl (a+(2*(m+4)+4+2)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1424) (b₃:=false) E97 H97 Zbound97 rfl (2*a+(2*(m+4)+4+2)) (by decide +kernel) <|
      pitch (v₀:=1424) (v₁:=715) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(2*(m+4)+4+2)) (by decide +kernel) <|
      pitch (v₀:=715) (v₁:=902) (b₃:=true) E99 H99 Zbound99 rfl (a+(2*(m+4)+4+3)) (by decide +kernel) <|
      pitch (v₀:=902) (v₁:=959) (b₃:=true) E100 H100 Zbound100 rfl (2*a+(2*(m+4)+4+3)) (by decide +kernel) <|
      pitch (v₀:=959) (v₁:=617) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(2*(m+4)+4+3)) (by decide +kernel) <|
      forkRoute (v₀:=617) (v₁:=1) E95 H95 Zbound95 false (by decide +kernel) <|
      Bay.fixed
theorem last3 (r : Nat) : Route (pg r) (book r) (gate r) (rank r) (bars a p (2*r+4) [true,false,true,true]) (four a p (2*r+4)) P102 B102 Z102 1 := by
  match r with
  | 0 => exact
      forkRoute (v₀:=1205) (v₁:=1052) E67 H67 Zbound67 true (by decide +kernel) <|
      pitch (v₀:=1052) (v₁:=1140) (b₃:=true) E68 H68 Zbound68 rfl (a+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1140) (v₁:=1244) (b₃:=true) E69 H69 Zbound69 rfl (2*a+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1244) (v₁:=1161) (b₃:=true) E70 H70 Zbound70 rfl (2*a-p-3+(4+0)) (by decide +kernel) <|
      pitch (v₀:=1161) (v₁:=1398) (b₃:=true) E71 H71 Zbound71 rfl (a+(4+1)) (by decide +kernel) <|
      pitch (v₀:=1398) (v₁:=1691) (b₃:=false) E72 H72 Zbound72 rfl (2*a+(4+1)) (by decide +kernel) <|
      pitch (v₀:=1691) (v₁:=1485) (b₃:=true) E73 H73 Zbound73 rfl (2*a-p-3+(4+1)) (by decide +kernel) <|
      forkRoute (v₀:=1485) (v₁:=1237) E74 H74 Zbound74 true (by decide +kernel) <|
      pitch (v₀:=1237) (v₁:=1295) (b₃:=true) E75 H75 Zbound75 rfl (a+(4+2)) (by decide +kernel) <|
      pitch (v₀:=1295) (v₁:=1388) (b₃:=true) E76 H76 Zbound76 rfl (2*a+(4+2)) (by decide +kernel) <|
      pitch (v₀:=1388) (v₁:=702) (b₃:=true) E77 H77 Zbound77 rfl (2*a-p-3+(4+2)) (by decide +kernel) <|
      pitch (v₀:=702) (v₁:=884) (b₃:=true) E78 H78 Zbound78 rfl (a+(4+3)) (by decide +kernel) <|
      pitch (v₀:=884) (v₁:=943) (b₃:=true) E79 H79 Zbound79 rfl (2*a+(4+3)) (by decide +kernel) <|
      pitch (v₀:=943) (v₁:=610) (b₃:=true) E80 H80 Zbound80 rfl (2*a-p-3+(4+3)) (by decide +kernel) <|
      forkRoute (v₀:=610) (v₁:=1) E81 H81 Zbound81 false (by decide +kernel) <|
      Bay.fixed
  | 1 => exact
      forkRoute (v₀:=1489) (v₁:=1241) E74 H74 Zbound74 true (by decide +kernel) <|
      pitch (v₀:=1241) (v₁:=1299) (b₃:=true) E75 H75 Zbound75 rfl (a+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1299) (v₁:=1387) (b₃:=true) E76 H76 Zbound76 rfl (2*a+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1387) (v₁:=1287) (b₃:=true) E77 H77 Zbound77 rfl (2*a-p-3+(6+0)) (by decide +kernel) <|
      pitch (v₀:=1287) (v₁:=1545) (b₃:=true) E78 H78 Zbound78 rfl (a+(6+1)) (by decide +kernel) <|
      pitch (v₀:=1545) (v₁:=1842) (b₃:=false) E79 H79 Zbound79 rfl (2*a+(6+1)) (by decide +kernel) <|
      pitch (v₀:=1842) (v₁:=1548) (b₃:=true) E80 H80 Zbound80 rfl (2*a-p-3+(6+1)) (by decide +kernel) <|
      forkRoute (v₀:=1548) (v₁:=1274) E81 H81 Zbound81 true (by decide +kernel) <|
      pitch (v₀:=1274) (v₁:=1326) (b₃:=true) E82 H82 Zbound82 rfl (a+(6+2)) (by decide +kernel) <|
      pitch (v₀:=1326) (v₁:=1421) (b₃:=true) E83 H83 Zbound83 rfl (2*a+(6+2)) (by decide +kernel) <|
      pitch (v₀:=1421) (v₁:=713) (b₃:=true) E84 H84 Zbound84 rfl (2*a-p-3+(6+2)) (by decide +kernel) <|
      pitch (v₀:=713) (v₁:=898) (b₃:=true) E85 H85 Zbound85 rfl (a+(6+3)) (by decide +kernel) <|
      pitch (v₀:=898) (v₁:=955) (b₃:=true) E86 H86 Zbound86 rfl (2*a+(6+3)) (by decide +kernel) <|
      pitch (v₀:=955) (v₁:=615) (b₃:=true) E87 H87 Zbound87 rfl (2*a-p-3+(6+3)) (by decide +kernel) <|
      forkRoute (v₀:=615) (v₁:=1) E88 H88 Zbound88 false (by decide +kernel) <|
      Bay.fixed
  | 2 => exact
      forkRoute (v₀:=1552) (v₁:=1278) E81 H81 Zbound81 true (by decide +kernel) <|
      pitch (v₀:=1278) (v₁:=1330) (b₃:=true) E82 H82 Zbound82 rfl (a+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1420) (b₃:=true) E83 H83 Zbound83 rfl (2*a+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1420) (v₁:=1300) (b₃:=true) E84 H84 Zbound84 rfl (2*a-p-3+(8+0)) (by decide +kernel) <|
      pitch (v₀:=1300) (v₁:=1565) (b₃:=true) E85 H85 Zbound85 rfl (a+(8+1)) (by decide +kernel) <|
      pitch (v₀:=1565) (v₁:=1863) (b₃:=false) E86 H86 Zbound86 rfl (2*a+(8+1)) (by decide +kernel) <|
      pitch (v₀:=1863) (v₁:=1559) (b₃:=true) E87 H87 Zbound87 rfl (2*a-p-3+(8+1)) (by decide +kernel) <|
      forkRoute (v₀:=1559) (v₁:=1281) E88 H88 Zbound88 true (by decide +kernel) <|
      pitch (v₀:=1281) (v₁:=1330) (b₃:=true) E89 H89 Zbound89 rfl (a+(8+2)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1424) (b₃:=true) E90 H90 Zbound90 rfl (2*a+(8+2)) (by decide +kernel) <|
      pitch (v₀:=1424) (v₁:=715) (b₃:=true) E91 H91 Zbound91 rfl (2*a-p-3+(8+2)) (by decide +kernel) <|
      pitch (v₀:=715) (v₁:=902) (b₃:=true) E92 H92 Zbound92 rfl (a+(8+3)) (by decide +kernel) <|
      pitch (v₀:=902) (v₁:=959) (b₃:=true) E93 H93 Zbound93 rfl (2*a+(8+3)) (by decide +kernel) <|
      pitch (v₀:=959) (v₁:=617) (b₃:=true) E94 H94 Zbound94 rfl (2*a-p-3+(8+3)) (by decide +kernel) <|
      forkRoute (v₀:=617) (v₁:=1) E95 H95 Zbound95 false (by decide +kernel) <|
      Bay.fixed
  | 3 => exact
      forkRoute (v₀:=1563) (v₁:=1285) E88 H88 Zbound88 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E89 H89 Zbound89 rfl (a+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1423) (b₃:=true) E90 H90 Zbound90 rfl (2*a+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1423) (v₁:=1306) (b₃:=true) E91 H91 Zbound91 rfl (2*a-p-3+(10+0)) (by decide +kernel) <|
      pitch (v₀:=1306) (v₁:=1575) (b₃:=true) E92 H92 Zbound92 rfl (a+(10+1)) (by decide +kernel) <|
      pitch (v₀:=1575) (v₁:=1873) (b₃:=false) E93 H93 Zbound93 rfl (2*a+(10+1)) (by decide +kernel) <|
      pitch (v₀:=1873) (v₁:=1563) (b₃:=true) E94 H94 Zbound94 rfl (2*a-p-3+(10+1)) (by decide +kernel) <|
      forkRoute (v₀:=1563) (v₁:=1281) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1281) (v₁:=1330) (b₃:=true) E96 H96 Zbound96 rfl (a+(10+2)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1424) (b₃:=true) E97 H97 Zbound97 rfl (2*a+(10+2)) (by decide +kernel) <|
      pitch (v₀:=1424) (v₁:=715) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(10+2)) (by decide +kernel) <|
      pitch (v₀:=715) (v₁:=902) (b₃:=true) E99 H99 Zbound99 rfl (a+(10+3)) (by decide +kernel) <|
      pitch (v₀:=902) (v₁:=959) (b₃:=true) E100 H100 Zbound100 rfl (2*a+(10+3)) (by decide +kernel) <|
      pitch (v₀:=959) (v₁:=617) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(10+3)) (by decide +kernel) <|
      forkRoute (v₀:=617) (v₁:=1) E95 H95 Zbound95 false (by decide +kernel) <|
      Bay.fixed
  | m+4 => exact
      forkRoute (v₀:=1567) (v₁:=1285) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1285) (v₁:=1334) (b₃:=true) E96 H96 Zbound96 rfl (a+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1334) (v₁:=1423) (b₃:=true) E97 H97 Zbound97 rfl (2*a+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1423) (v₁:=1306) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(2*(m+4)+4+0)) (by decide +kernel) <|
      pitch (v₀:=1306) (v₁:=1575) (b₃:=true) E99 H99 Zbound99 rfl (a+(2*(m+4)+4+1)) (by decide +kernel) <|
      pitch (v₀:=1575) (v₁:=1873) (b₃:=false) E100 H100 Zbound100 rfl (2*a+(2*(m+4)+4+1)) (by decide +kernel) <|
      pitch (v₀:=1873) (v₁:=1563) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(2*(m+4)+4+1)) (by decide +kernel) <|
      forkRoute (v₀:=1563) (v₁:=1281) E95 H95 Zbound95 true (by decide +kernel) <|
      pitch (v₀:=1281) (v₁:=1330) (b₃:=true) E96 H96 Zbound96 rfl (a+(2*(m+4)+4+2)) (by decide +kernel) <|
      pitch (v₀:=1330) (v₁:=1424) (b₃:=true) E97 H97 Zbound97 rfl (2*a+(2*(m+4)+4+2)) (by decide +kernel) <|
      pitch (v₀:=1424) (v₁:=715) (b₃:=true) E98 H98 Zbound98 rfl (2*a-p-3+(2*(m+4)+4+2)) (by decide +kernel) <|
      pitch (v₀:=715) (v₁:=902) (b₃:=true) E99 H99 Zbound99 rfl (a+(2*(m+4)+4+3)) (by decide +kernel) <|
      pitch (v₀:=902) (v₁:=959) (b₃:=true) E100 H100 Zbound100 rfl (2*a+(2*(m+4)+4+3)) (by decide +kernel) <|
      pitch (v₀:=959) (v₁:=617) (b₃:=true) E101 H101 Zbound101 rfl (2*a-p-3+(2*(m+4)+4+3)) (by decide +kernel) <|
      forkRoute (v₀:=617) (v₁:=1) E95 H95 Zbound95 false (by decide +kernel) <|
      Bay.fixed
#print axioms last3
end
end Current.Wide.Bay
