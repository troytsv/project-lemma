import SevenCert
import CapCalc

namespace Route38
open Route7

/- A small set of labels where no two target columns intersect. -/
def blockers (T F : Chart) :=
  (ordered T).flatMap fun p => (pairs F).map fun q => row (p,q)

def broad (T F : Chart) : Bool :=
  (F.all fun x => T.contains x) && F.Nodup &&
    ((marks T).length ≤ 1 || (marks T).length + 1 ≤ F.length) &&
    !(blockers T F).contains O

def broadRows (T F : Chart) := demandRows T ++ blockers T F
end Route38
