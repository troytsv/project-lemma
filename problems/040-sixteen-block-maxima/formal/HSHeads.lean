import HSHeadLL
import HSHeadLR
import HSHeadRL
import HSHeadRR
import PJBookSix

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace Cov.HighSuffix.Pilot
open Cov.PreJoin.Book

def wL : List Nat := wLL ++ wLR
def kL : List (List Nat) := kLL ++ kLR
theorem fL : Flow r6L wL kL := fLL.append fLR

def wR : List Nat := wRL ++ wRR
def kR : List (List Nat) := kRL ++ kRR
theorem fR : Flow r6R wR kR := fRL.append fRR

def w : List Nat := wL ++ wR
def k : List (List Nat) := kL ++ kR
theorem f : Flow r6 w k := fL.append fR

end Cov.HighSuffix.Pilot
