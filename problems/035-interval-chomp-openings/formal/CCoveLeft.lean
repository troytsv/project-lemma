import CCoveShade
import CCoveWatch
import CCoveStep0
set_option maxHeartbeats 1800000
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p i n : Nat}

theorem entry0 : Path key P0 B0 3 (fixed a p ++ pairs a p 2 6) P16 B16 35 :=
    pitch (key:=key) (b:=true) (z:=3) (y:=5) E0 H0 rfl keyY (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=5) (y:=7) E1 H1 rfl keyH (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=7) (y:=12) E2 H2 rfl keyZ (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=12) (y:=16) E3 H3 rfl keyK (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=16) (y:=23) E4 H4 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=23) (y:=28) E5 H5 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=28) (y:=29) E6 H6 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=29) (y:=31) E7 H7 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E8 H8 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E9 H9 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E10 H10 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E11 H11 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E12 H12 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E13 H13 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E14 H14 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=35) E15 H15 rfl keyU (by decide +kernel) <|
      still

theorem loopR : Path key P16 B16 35 (pairs a p i 2) P16 B16 35 :=
    (more (key:=key) (z:=35) (y:=31) E16 H16 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E17 H17 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E18 H18 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=31) E19 H19 rfl keyR (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=31) (y:=35) E20 H20 rfl keyU (by decide +kernel) <|
      still

theorem stopR : Path key P16 B16 35 ([]) P21 B21 35 :=
    leave (key:=key) (z:=35) (y:=35) E16 H16 keySkip (by decide +kernel)

theorem entryU : Path key P21 B21 35 (strip a p n 5) P26 B26 36 :=
    pitch (key:=key) (b:=true) (z:=35) (y:=36) E21 H21 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=36) (y:=36) E22 H22 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=36) (y:=36) E23 H23 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=36) (y:=36) E24 H24 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=36) (y:=36) E25 H25 rfl keyU (by decide +kernel) <|
      still

theorem loopU : Path key P26 B26 36 (strip a p i 2) P26 B26 36 :=
    (more (key:=key) (z:=36) (y:=36) E26 H26 keySkip (by decide +kernel)).along <|
      pitch (key:=key) (b:=true) (z:=36) (y:=36) E27 H27 rfl keyU (by decide +kernel) <|
      pitch (key:=key) (b:=true) (z:=36) (y:=36) E28 H28 rfl keyU (by decide +kernel) <|
      still

theorem stopU : Path key P26 B26 36 ([]) P29 B29 36 :=
    leave (key:=key) (z:=36) (y:=36) E26 H26 keySkip (by decide +kernel)
#print axioms loopR
end
end Current.Cove
