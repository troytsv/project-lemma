module

public import Lemma040.GLBase

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

def p0 : Mask := {1,5,10}
def p1 : Mask := {2,6,8}
def p2 : Mask := {3,4,9}
def n0 : Mask := {1,6,9}
def n1 : Mask := {2,4,10}
def n2 : Mask := {3,5,8}
def lines : Family := {p0,p1,p2,n0,n1,n2}
def side (i : Nat) := if i = 0 then rows else cols
def opp (i : Nat) : Nat := 7-i
def tower (T : Family) (i : Nat) : Family := T.filter (fun X => i ∈ X)
def crossing (T : Family) (i : Nat) : Family := T.filter (fun X => i ∈ cell X)

/-- Expose both filters in their defining module, so all branches use one
    equation declaration for each. -/
theorem sum_tower (T : Family) (w : Mask → Nat) (i : Nat) :
    (∑ X ∈ tower T i, w X) = ∑ X ∈ T, if i ∈ X then w X else 0 := by
  rw [tower,sum_filter]

theorem sum_crossing (T : Family) (w : Mask → Nat) (i : Nat) :
    (∑ X ∈ crossing T i, w X) = ∑ X ∈ T, if i ∈ cell X then w X else 0 := by
  rw [crossing,sum_filter]

structure View (T : Family) (w : Mask → Nat) (m h : Nat) : Prop where
  mp : 0 < m
  hp : 0 < h
  lim : h ≤ 2
  pos : ∀ X ∈ T, 0 < w X
  tri : ∀ X ∈ T, Trip X
  agree : ∀ X ∈ T, ∀ Y ∈ T, Disjoint (cell X) (cell Y) → core X = core Y ∨ tag X = tag Y
  cm : ∀ X ∈ T, 2 * (∑ Y ∈ T.filter (fun Y => core Y = core X), w Y) < 3*m
  tm : ∀ X ∈ T, (∑ Y ∈ T.filter (fun Y => tag Y = tag X), w Y) ≤ m
  visits : ∀ i ∈ cells, (∑ X ∈ crossing T i, w X) = m
  hub : ∀ i ∈ hubs, (∑ X ∈ tower T i, w X) = h
  balanced : ∀ i ∈ hubs, ∀ R ∈ side i, (∑ X ∈ tower T i, (cell X ∩ R).card * w X) = h
  transversal : ∀ X ∈ T, ∀ i ∈ hubs, i ∉ X → ∀ R ∈ side i, (cell X ∩ R).card = 1
  proper : ∀ X ∈ T, ∀ i ∈ hubs, i ∈ X → cell X ∉ side i

end Capacity16.Grid
