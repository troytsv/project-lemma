module

public import Lemma040.SLOrbit

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


/-- Mirror and shear of the affine grid, two adjacent swaps outside,
    then a double swap outside. The last permutation flips two singles. -/
def forward : Nat → Nat
  | 0 => 0xfedc786ab9543120
  | 1 => 0xfedc786543ab9210
  | 2 => 0xefdcba9876543210
  | 3 => 0xfdecba9876543210
  | _ => 0xefcdba9876543210

def backward : Nat → Nat
  | 0 => 0xfedc786ab9543120
  | 1 => 0xfedc453ab9876210
  | 2 => 0xefdcba9876543210
  | 3 => 0xfdecba9876543210
  | _ => 0xefcdba9876543210

/-- All three complementary pairs use the same mode alphabet. -/
def mapMode (rule j t : Nat) : Nat :=
  match rule with
  | 0 => if t = 2 then 3 else if t = 3 then 2 else t
  | 1 => if t = 1 then 3 else if t = 2 then 1 else if t = 3 then 2 else t
  | 2 | 3 => t
  | _ => if j < 2 then (if t = 4 then 5 else if t = 5 then 4 else t) else t

def mapPair (rule j : Nat) : Nat :=
  match rule with
  | 2 => if j = 0 then 1 else if j = 1 then 0 else j
  | 3 => if j = 1 then 2 else if j = 2 then 1 else j
  | _ => j

def Part (d j : Nat) : Prop :=
  ∀ t ∈ range 6, mapMode d j t < 6 ∧
    send (act (forward d)) (permit j t) = permit (mapPair d j) (mapMode d j t) ∧
    send (act (forward d)) (need j t) = need (mapPair d j) (mapMode d j t)

instance (d j : Nat) : Decidable (Part d j) := by unfold Part; infer_instance

theorem valid0 : Valid (forward 0) (backward 0) := by decide +kernel
theorem part00 : Part 0 0 := by decide +kernel

end Capacity16.Pencil7
