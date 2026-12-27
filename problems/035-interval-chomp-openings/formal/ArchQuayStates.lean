import ArchQuayInside
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
def pl (x : Bool) : Joint := ⟨false,true,x,true⟩
def h1 (b : Bool) : Joint := ⟨b,true,false,true⟩
def h0 (b : Bool) : Tip := ⟨true,b,false⟩
def pool : List (Nat × Bool) := [(342,false),(343,true),(347,true),(348,false),(365,true),(366,false),(370,false),(371,true),(416,true),(417,false),(421,false),(422,true),(436,false),(437,true),(440,true),(441,false),(932,true),(933,false),(950,true),(979,true),(995,true),(1034,false),(1035,true),(1036,true),(1039,true),(1061,true),(1062,false),(1075,true),(1095,true),(1100,true),(1105,true),(1461,true),(1472,true),(1519,true),(1520,false),(1521,true),(1522,true),(1523,false),(1553,true)]
def valid (z : Nat) (x : Bool) := (z,x)∈pool
def visits (z : Nat × Bool) :=
  ([false,true].all fun x => [false,true].all fun y =>
    pool.contains (stride (pl x) (pl y) z.1, (z.2 ^^ x) ^^ y)) &&
  ([false,true].all fun b=>doneAt (pl z.2) dropD (h1 b) (h0 b) z.1==1)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem allSteps : pool.all visits=true := by decide +kernel
theorem boolMem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
theorem stepH (z : Nat) (d x y : Bool) (l : valid z d) :
    valid (stride (pl x) (pl y) z) ((d ^^ x) ^^ y) := by
  have t:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp allSteps _ l)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp t.1 x (boolMem x)) y (boolMem y))

theorem endH (z : Nat) (d b : Bool) (l : valid z d) :
    doneAt (pl d) dropD (h1 b) (h0 b) z=1 := by
  have t:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp allSteps _ l)
  exact beq_iff_eq.mp (List.all_eq_true.mp t.2 b (boolMem b))

theorem firstH (x y u v : Bool) :
    valid (openAt (pl x) (pl y) (pl u) (pl v) 3) (((x ^^ y) ^^ u) ^^ v) := by
  cases x <;>cases y <;>cases u <;>cases v <;>unfold valid <;>decide +kernel
#print axioms firstH
#print axioms stepH
#print axioms endH
end Quay
end
end Current.Wide.Arch

