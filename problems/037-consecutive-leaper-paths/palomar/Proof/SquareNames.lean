module

public import Proof.Turning
public import Proof.Upper

@[expose] public section
namespace Thin.Square
open Zebra Finset
abbrev Sq (r : ℕ) := Cell (3*r+1) (3*r+1)
def mid (r x : ℕ) := r≤x ∧ x≤2*r
def core {r : ℕ} (p : Sq r) := mid r p.1 ∧ mid r p.2
def rim {r : ℕ} (p : Sq r) := mid r p.1 ∨ mid r p.2
def out {r : ℕ} (p : Sq r) := ¬rim p

/-- Fold the even local coordinates toward zero and the odd ones
    toward r. For odd r the result is always even. -/
def fold (r x : ℕ) := if x%2=0 then x else r-x
def sum {r : ℕ} (p : Sq r) := fold r (p.1-r) + fold r (p.2-r)

open scoped Classical in
noncomputable def select {r : ℕ} (P : Sq r → Prop) : Finset (Sq r) := univ.filter P

@[simp] theorem mem_select {r : ℕ} {P : Sq r → Prop} (p : Sq r) : p ∈ select P ↔ P p := by
  classical
  simp [select]

noncomputable def high (r : ℕ) := select (r:=r) (fun p => core p ∧ r-1 < sum p)
noncomputable def seam (r : ℕ) :=
  select (r:=r) (fun p => core p ∧ sum p = r-1 ∧ (p.1.val-r)%2=0)
noncomputable def dark (r : ℕ) :=
  select (r:=r) (fun p => core p ∧ (p.1.val-r)%2=1 ∧ (p.2.val-r)%2=1)
noncomputable def covered (r : ℕ) := select (r:=r) rim
noncomputable def coveredOdd (r : ℕ) := select (r:=r) (fun p => rim p ∧ shade p=1)

end Thin.Square
