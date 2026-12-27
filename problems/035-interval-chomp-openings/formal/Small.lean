import Compact

namespace Five
open CheckGame

def Recurrence (P : Nat → Prop) := ∀ z, Known labels z →
  (P z ↔ ¬immediate z ∧ ∀ y ∈ children z, ¬P y)

theorem reduces {c q : Nat} (hc : c < 8) (hq : q < 64) (v : closed c q)
    {P : Nat → Prop} (law : Recurrence P) :
    (∀ i, i<5 → ¬P (child c q i)) ↔ small c q := by
  have e := List.all_eq_true.mp ports c (List.mem_range.mpr hc)
  have k := List.all_eq_true.mp e q (List.mem_range.mpr hq)
  simp only [test,v,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at k
  rw [← k.2, List.all_eq_true]
  apply forall_congr'
  intro i
  simp only [List.mem_range]
  apply forall_congr'
  intro h
  have sub := List.all_eq_true.mp k.1 i (List.mem_range.mpr h)
  have seen : Known labels (child c q i) := by simpa [Known] using sub
  have hx := correct certified (P:=P) law seen
  simp [hx]

theorem checked : Recurrence (fun x => label labels x = 1) :=
  fun _ h => (rule certified h).2

theorem fullRow : small 7 63 := by decide
theorem offOne : ¬small 7 62 ∧ ¬small 7 61 ∧ ¬small 7 59 := by decide
theorem defects : small 7 11 ∧ small 7 13 ∧ small 7 14 := by decide

#print axioms Five.certified
#print axioms Five.ports
#print axioms Five.reduces
#print axioms Five.checked
end Five

