import ArchLensStates
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Lens
open Profile CapeRead Relay Cape Mast
set_option maxHeartbeats 1800000

theorem test1 : Push j1 true true set0 set1 := tested (by decide +kernel)
theorem test2 : Push j2 false false set1 set2 := tested (by decide +kernel)
theorem test3 : Push j3 true false set2 set3 := tested (by decide +kernel)
theorem test4 : Push j4 false false set3 set4 := tested (by decide +kernel)
theorem test5 : Push j5 true false set4 set5 := tested (by decide +kernel)
theorem test6 : Push j6 false false set5 set4 := tested (by decide +kernel)
theorem test7 : Push j7 true false set4 set6 := tested (by decide +kernel)
theorem test8 : Push j8 false false set6 set7 := tested (by decide +kernel)
theorem endTest : done set7=true := by decide +kernel
theorem lateTest (b : (t,Tag.late)∈set7) : final t true≠1 := by
  have v:=List.all_eq_true.mp endTest _ b
  simpa using v
theorem downTest {p : Bool} (b : (t,Tag.down p)∈set7) : final t false=1 ↔ p=true := by
  have v:=List.all_eq_true.mp endTest _ b
  cases p <;>simp_all
#print axioms test5
#print axioms downTest
#print axioms lateTest
end Lens
end
end Current.Wide.Arch

