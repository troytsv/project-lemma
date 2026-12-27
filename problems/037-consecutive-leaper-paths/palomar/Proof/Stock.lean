module

public import Proof.GemInventory
public import Proof.CloseGem
public import Proof.SqBound

@[expose] public section
namespace Thin.Gem
open Finset

variable {r : ℕ} {s t : Node} {T : Trace Node}

def stock (r : ℕ) := 4*r*(r+1)+(r+1)*(r+1)+(if r%2=0 then r*r else r*(r+1))

theorem enough (r : ℕ) :
    stock r+2=Square.limitAt r false ∧
    Square.limitAt r true + (if r%2=0 then 1 else 0)=stock r := by
  have odd : 4*r*(r+1)+(r+1)*(r+1)+r*(r+1)+(r+1)=2*(r+1)*(3*r+1) := by ring
  have even : 4*r*(r+1)+(r+1)*(r+1)+r*r+(2*r+2)=2*(r+1)*(3*r+1)+1 := by ring
  by_cases e : r%2=0
  · have d : r%2≠1 := by omega
    simp only [stock,Square.limitAt,Square.quota,ite_eq_left e,ite_eq_right d,ite_true,Bool.false_eq_true,ite_false]
    have h : 2*r+2≤2*(r+1)*(3*r+1) := by
      have := Nat.mul_le_mul_left (2*(r+1)) (show 1≤3*r+1 by omega)
      omega
    omega
  have d : r%2=1 := by omega
  simp only [stock,Square.limitAt,Square.quota,ite_eq_left d,ite_eq_right e,ite_true,Bool.false_eq_true,ite_false]
  omega

def items (T : Trace Node) := (Finset.range T.n).image T.f

theorem contents {x : Node} : x∈items T ↔ T.Has x := by
  simp only [items,mem_image,mem_range,Trace.Has]

theorem item_bound (T : Trace Node) : (items T).card≤T.n :=
  card_image_le.trans (Nat.le_of_eq (card_range T.n))

theorem full_stock (d : Follows (r:Int) (matrix r) (panels r) s t T) :
    stock r≤T.n := by
  refine (inventory r (items T) ?_).trans (item_bound T)
  intro x h
  apply contents.mpr
  cases x with
  | base p => exact (d.bases p).mpr h
  | via p => exact (d.joins p).mpr h
  | port a p => exact (d.sides a p).mpr h

theorem near_stock (d : Follows (r:Int) (matrix r) (punched r) s t T) :
    stock r≤T.n+1 := by
  let missing := Node.port 0 (2*(r:Int),2*(r:Int)-1)
  refine (inventory r (insert missing (items T)) ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (item_bound T) 1))
  intro x h
  apply mem_insert.mpr
  cases x with
  | base p => exact .inr (contents.mpr ((d.bases p).mpr h))
  | via p => exact .inr (contents.mpr ((d.joins p).mpr h))
  | port a p =>
    by_cases z : a=0 ∧ p=(2*(r:Int),2*(r:Int)-1)
    · obtain ⟨rfl,rfl⟩ := z;exact .inl rfl
    exact .inr (contents.mpr ((d.sides a p).mpr ⟨h,z⟩))

end Thin.Gem
