import NearLineMiddlePassChipPeak
import NearLineMiddlePassIndexJoin
namespace NearPass
open Interval NearRim Index

theorem fromChips {a c : Nat} (s : Size a c) (sw : Hinge.GuardedLaw a c) (cover : CoverLaw a c)
    (ch : Chips a c) (v : Early.CloseCut a c) :
    Local a c off (first a c) (4*a-3) (second a c) (fan a) :=
  assembled s v (Index.pen s) (Index.short s sw cover ch) (Index.peak s sw cover ch) cover (Index.thirdLaw s)

#print axioms fromChips
end NearPass
