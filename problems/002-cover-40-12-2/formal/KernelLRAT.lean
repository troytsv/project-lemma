module
public import Std.Tactic.BVDecide.Reflect
import all Std.Sat.CNF.Basic
import all Std.Sat.CNF.Sat
import all Std.Tactic.BVDecide.LRAT.Internal.Rup
import all Std.Tactic.BVDecide.LRAT.Internal.Rat
import all Std.Tactic.BVDecide.LRAT.Internal.Empty
import all Std.Tactic.BVDecide.LRAT.Internal.Delete
import all Std.Tactic.BVDecide.LRAT.Internal.Basic
import all Std.Tactic.BVDecide.LRAT.Internal.Assignment
import all Std.Tactic.BVDecide.LRAT.Internal.Add
import all Std.Tactic.BVDecide.LRAT.Internal.Checker


/-! A small pair-cover instance checked by kernel reduction of an external LRAT
certificate. The variables 0,1,2 (respectively 3,4,5) name pairs 01,02,12
in the first (respectively second) block. -/
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace CoverForty.LRATPilot
open Std.Sat Std.Tactic.BVDecide.Reflect

def clauses : Array (List (Nat × Bool)) :=
  #[[(0,true),(3,true)], [(1,true),(4,true)], [(2,true),(5,true)],
    [(0,false),(1,false)], [(0,false),(2,false)], [(1,false),(2,false)],
    [(3,false),(4,false)], [(3,false),(5,false)], [(4,false),(5,false)]]

def formula : CNF Nat := ⟨clauses.map CNF.Clause.ofLiterals⟩

private def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addRup 10 #[-6] #[8,9,1,2,4], .addRup 11 #[3] #[10,3],
    .addRup 12 #[-1] #[11,5], .addRup 13 #[-2] #[11,6],
    .addRup 14 #[4] #[12,1], .addRup 15 #[5] #[13,2], .addEmpty 16 #[14,15,7]]

theorem pilot_unsat : formula.Unsat :=
  Std.Tactic.BVDecide.LRAT.check_sound certificate formula (by cbv)

-- Omitting the terminal conflict invalidates the certificate.
example : Std.Tactic.BVDecide.LRAT.check certificate.pop formula = false := by cbv


/-- Six clauses emitted by the general slot encoding at (2,1,1). -/
def slotPilot : CNF Nat :=
  ⟨(#[[(2,false),(3,false)],[(0,false),(2,true)],[(1,false),(3,true)],
       [(5,true)],[(5,false),(0,true)],[(5,false),(1,true)]] :
       Array (List (Nat × Bool))).map CNF.Clause.ofLiterals⟩

private def slotCertificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addRup 7 #[1] #[4,5], .del #[5], .addRup 8 #[3] #[7,2],
    .addRup 9 #[-4] #[8,1], .addRup 10 #[-2] #[9,3], .addEmpty 11 #[4,10,6]]

theorem slotPilot_unsat : slotPilot.Unsat :=
  Std.Tactic.BVDecide.LRAT.check_sound slotCertificate slotPilot (by cbv)

#print axioms slotPilot_unsat
#print axioms pilot_unsat
end CoverForty.LRATPilot
