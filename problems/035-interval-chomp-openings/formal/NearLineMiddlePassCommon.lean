import NearLineMiddlePassReturn
import NearLineMiddleHallClose
import NearLineMiddleLowCClose
import NearLineMiddleHighABand
import NearLineMiddleHighA
import NearLineMiddlePassParity
import NearLineMiddleProtectedTarget
import NearLineMiddlePassShellWin
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem common (s : Size a c) : Common a c := by
  have ll := lowLaw s
  have hl := highLaw s (fanRule s)
  have hh := hallLaw s ll hl
  exact ⟨hl,hh,bandOneLaw s ll hl,middleLaw s hl hh (shellLaw s hl),
    protectedTarget s ll hl hh,lowCLaw s ll hl hh (extendedE s ll hl hh) (protectedLaw s ll hl hh)⟩

theorem join (s : Size a c) (h : Critical a c) (b : Table.Base a c) (p : PacketLaw a c) (k : Table.Tips a c) :
    Local a c off (first a c) (4*a-3) (second a c) (fan a) :=
  reduce s (prefixLaw s (common s) h p) (Table.law s b (common s) k)

#print axioms common
#print axioms join

end
end NearPass.Band
