import MiddlePassChipPeak
import MiddlePassIndexJoin
namespace MiddlePass
open Interval Rim Index

theorem fromChips {a c : Nat} (s : Size a c) (sw : Hinge.GuardedLaw a c) (cover : CoverLaw a c)
    (ch : Chips a c) :
    Local a c off (first a c) (4*a-3) (second a c) (fan a) :=
  assembled s (Index.pen s) (Index.short s sw cover ch) (Index.peak s sw cover ch) cover (Index.thirdLaw s)

#print axioms fromChips
end MiddlePass
