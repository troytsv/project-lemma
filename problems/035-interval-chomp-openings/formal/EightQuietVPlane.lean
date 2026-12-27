import EightQuietVSpec
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

def normal (s:Nat) := if s<3 then s else s-s%2
def address (u n:Nat) := 2^13*n + (2^7*(u%64)+127)
def raw (g s:Nat) := (if g=3 then stop3 else stop4) s
def side (g s:Nat) := (if g=3 then rear3 else rear4) s
def lens (i:Nat) := if i<7 then sky 20 else if i<13 then plane i 20 else plane (i-13) 20
def take (p:Nat) := Packed.up 20 lens p 20 &&& sky 13
def climb (p:Nat) := either (fun i=>lift 20 (i+1) (jam 20 p (6-i))) 6
def sweep (g s:Nat) :=
  take (Tower.table g s) == raw g (normal s) &&
  take (climb (Tower.table g s)) == side g (normal s)

theorem check30 : sweep 3 0 := by decide +kernel
theorem check31 : sweep 3 1 := by decide +kernel
theorem check32 : sweep 3 2 := by decide +kernel
theorem check33 : sweep 3 3 := by decide +kernel
theorem check34 : sweep 3 4 := by decide +kernel
theorem check35 : sweep 3 5 := by decide +kernel
theorem check36 : sweep 3 6 := by decide +kernel
theorem check37 : sweep 3 7 := by decide +kernel
theorem check40 : sweep 4 0 := by decide +kernel
theorem check41 : sweep 4 1 := by decide +kernel
theorem check42 : sweep 4 2 := by decide +kernel
theorem check43 : sweep 4 3 := by decide +kernel
theorem check44 : sweep 4 4 := by decide +kernel
theorem check45 : sweep 4 5 := by decide +kernel
theorem check46 : sweep 4 6 := by decide +kernel
theorem check47 : sweep 4 7 := by decide +kernel
theorem sample (hg:g=3∨g=4) (h:s<8) : sweep g s := by
  have cases : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
  rcases hg with rfl|rfl <;> rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact check30 | exact check31 | exact check32 | exact check33 | exact check34 | exact check35 | exact check36 | exact check37 | exact check40 | exact check41 | exact check42 | exact check43 | exact check44 | exact check45 | exact check46 | exact check47


end
end Interval.Eight.Little
