import UnbalancedData
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace Design16.Unbalanced

set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option cbv.maxSteps 5000000
set_option cbv.warning false

def rowOK (r : Row) : Bool :=
  decide (r.1 < 65536) &&
  ((List.finRange 16).countP (fun i => r.1.testBit i.val) == 7) &&
  decide (0 < r.2 ∧ r.2 ≤ denominator) &&
  decide (r.1.testBit 15 = true → r.2 = denominator)

theorem all_rows : rows.all rowOK = true := by decide_cbv

private def increasing : List Nat → Bool
  | a :: b :: rest => decide (a < b) && increasing (b :: rest)
  | _ => true

private theorem increasing_sound : ∀ l, increasing l = true → l.IsChain (· < ·)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
    have ⟨hab, remaining⟩ := Bool.and_eq_true_iff.mp h
    exact List.isChain_cons_cons.mpr ⟨of_decide_eq_true hab, increasing_sound (b :: rest) remaining⟩

theorem sorted_masks : (rows.map Prod.fst).IsChain (· < ·) :=
  increasing_sound _ (by decide_cbv)

theorem mark_count : (through 15 rows).length = 35 := by decide_cbv

theorem ordinary_count : (through 8 (through 2 (through 0 (through 15 rows)))).length = 3 := by
  decide_cbv

end Design16.Unbalanced
