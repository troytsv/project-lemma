import NearLineMiddlePassTopsClose
import NearLineMiddleSwitchQApex
import NearLineMiddleSwitchCanClose
import NearLineMiddleSwitchRailClose
import NearLineMiddleFringeTallTriple
import NearLineMiddleFlexCIsle
import NearLineMiddlePassChipEnd
import NearLineMiddleSwitchMaskChip
import NearLineMiddleRidgeTwo
import NearLineMiddleCanopyOne

namespace NearPass
open Interval NearRim Hall Band
variable {a c : Nat}

namespace Index

theorem covered (s : Size a c) (sw : Hinge.GuardedLaw a c) : CoverLaw a c := by
  have front : Anchor.Gap.FrontLaw a c :=
    Anchor.Gap.frontP s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
      (Table.prot s) (Table.double s) (Table.origin s)
  have left : Canopies a c := fun u=>can s sw (centerReady s) (handles s) u
  exact ⟨left,fun u=>ridgeOne s sw left u,fun u=>Ridge2.win s sw (centerReady s) (handles s) front u⟩

theorem replies (s : Size a c) (sl : SpurLaw a c) (wl : Switch.WideLaw a c)
    (ox : Switch.OddExit a c) : DReplies a c := by
  have canopy : CanLaw a c := canLaw s
  have cl : FlexCLaw a c := flexCLaw s wl ox sl canopy
  have fl : FlankLaw a c := flankLaw s
  have rl : RunLaw a c := runLaw s wl ox
  have dl : DryLaw a c := dryLaw s cl
  have d : IsleDryLaw a c := isleDryLaw s dl
  have step : IsleStepLaw a c := isleStep s d
  have fs : IsleFull a c := isleFull s fl d rl
  have f4 : IsleFour a c := fun f h g o u n=>fs f h g o (.inl u) n
  have os : OpenSix a c := openSix s step fs wl ox
  have cap := apex s (tall s fl dl rl canopy) fl canopy rl
  refine ⟨?_, ?_, markZ s cl wl ox, markY s cl wl ox, markX s cl wl ox⟩
  · intro i t l o P f
    have := f.hi
    by_cases e : i=a-4
    · subst i;exact cap.1 t o f
    exact islandFull s step f4 os l (by omega) o f
  intro i t l o P f
  have := f.hi
  by_cases e : i=a-4
  · subst i;exact cap.2 t o f
  exact minusOpen s os l (by omega) o f

theorem allChips (s : Size a c) (sw : Hinge.GuardedLaw a c) (cover : CoverLaw a c) :
    Chips a c := by
  have sl : SpurLaw a c := spurLaw s sw (notchLaw s sw) (Switch.Rails.barsLaw s)
  have wl : Switch.WideLaw a c :=
    Anchor.Gap.wideLaw s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
      (Table.prot s) (Table.double s) (Table.origin s)
      (extendedE s (lowLaw s) (Table.highRule s) (common s).hall)
  have ox : Switch.OddExit a c :=
    Anchor.Gap.thirdOdd s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
      (Table.prot s) (Table.double s) (Table.origin s)
  exact chips s sw cover (Chip.low s wl ox) (brief s) (fringeLaw s)
    (doubled s sl (Double.lowB s wl ox) (Strip.lowB s wl ox)) (replies s sl wl ox)

end Index

theorem proved (s : NearRim.Size a c) (v : Index.Early.CloseCut a c) :
    Interval.Local a c Interval.off (NearRim.first a c) (4*a-3) (NearRim.second a c) (NearRim.fan a) := by
  have sw : Hinge.GuardedLaw a c := Switch.guarded s
  have cover := Index.covered s sw
  exact fromChips s sw cover (Index.allChips s sw cover) v

#check proved
#print axioms proved
end NearPass
