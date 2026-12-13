module

public import Pairing

@[expose] public section

namespace SixCenter
open Zebra Zebra.Six
variable {n m : ℕ}

def tag (x : Cell 6 n) : Prop := x.1.val=2 ∨ x.1.val=3 ∨
    ((x.1.val=1 ∨ x.1.val=4) ∧ 2 ≤ x.2.val%4)

theorem tags (x : Cell 6 n) : tag x ↔ x ∈ marked n := by
  rw [member]; unfold tag; tauto

theorem balance (x : Cell 6 n) (h : x ∈ marked n) :
    ShortSix.mirror x ∈ marked n ∧ color (ShortSix.mirror x) ≠ color x := by
  rw [member] at h ⊢
  simp only [color, ShortSix.mirror]
  omega

theorem shade (r : n%4=2) (len : m=6*n-4) {f : Fin m → Cell 6 n} (path : Physical.valid f)
    (i : Fin m) : tag (f i) ↔
     (i.val < 3*n-2 ∧ i.val%2=1) ∨ (3*n-2 ≤ i.val ∧ i.val%2=0) := by
  have p := (Physical.samePath _).mpr path
  have hit : ∀ x y : Cell 6 n, Move x y → x ∈ marked n ∨ y ∈ marked n :=
    fun x y e => (edges x y e).1
  have flip : ∀ x y : Cell 6 n, Move x y → color x + color y = 1 := fun x y e => (edges x y e).2
  have a := mixed_cover p (marked n) hit color flip (both (by omega))
  have b := Six.size r
  have eq : (marked n).card = 3*n-2 := by omega
  have inj : Function.Injective (@ShortSix.mirror n) := by
    intro x y e
    simp only [ShortSix.mirror, Prod.mk.injEq,Fin.ext_iff] at e
    apply Prod.ext <;> apply Fin.ext <;> omega
  rw [tags,←eq]
  exact pattern p _ hit (by omega) color flip ShortSix.mirror inj balance i

theorem turn (r : n%4=2) (len : m=6*n-4) {f : Fin m → Cell 6 n} (path : Physical.valid f)
    (i j : Fin m) (next : i.val+1=j.val) :
    (tag (f i) ∧ tag (f j) ↔ j.val=3*n-2) := by
  rw [shade r len path,shade r len path]
  omega

def crosses (x y : Cell 6 n) : Prop := (x.1.val=2 ∨ x.1.val=3) ∧
    (y.1.val=1 ∨ y.1.val=4) ∧ 2 ≤ y.2.val%4

theorem joinRows (r : n%4=2) (len : m=6*n-4) {f : Fin m → Cell 6 n} (path : Physical.valid f)
    (i j : Fin m) (next : i.val+1=j.val) :
    (crosses (f i) (f j) ∨ crosses (f j) (f i) ↔ j.val=3*n-2) := by
  rw [←turn r len path i j next]
  have e := (Physical.sameStep _ _).mpr (path.2 i j next)
  let d := fun (u v : ℕ) => max u v - min u v
  change (d (f i).1.val (f j).1.val = 2 ∧ d (f i).2.val (f j).2.val = 3) ∨
    (d (f i).1.val (f j).1.val = 3 ∧ d (f i).2.val (f j).2.val = 2) at e
  unfold d at e
  unfold tag crosses
  omega

theorem attained (n : ℕ) (hn : 10 ≤ n) (r : n%4=2) :
    ∃ f : Fin (6*n-4) → Cell 6 n, Physical.valid f := by
  apply (ShortSix.complete n _).mpr
  by_cases big : 14 ≤ n
  · have h : ShortSix.longest n = SixRow.bound n := by unfold ShortSix.longest; split <;> omega
    rw [h]; simp [SixRow.bound,r]
  interval_cases n <;> decide
#print axioms shade
#print axioms turn
#print axioms joinRows
#print axioms attained
end SixCenter
