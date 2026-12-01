import Physical

namespace Design13

def predecessor (i : Nat) : Nat := if i < 5 then (i+4)%5 else i

def rotationAt (q : PointSet) : Bool := (List.range 13).all fun i =>
  (fiveCycle q).val.testBit i == q.val.testBit (predecessor i)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem rotation_table : ∀ q : PointSet, rotationAt q = true := by decide +kernel

theorem rotation_at (q : PointSet) (i : Fin 13) :
    (fiveCycle q).val.testBit i.val = q.val.testBit (predecessor i.val) := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (rotation_table q) _ (List.mem_range.mpr i.isLt))

end Design13
