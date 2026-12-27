module

public import Proof.Path

@[expose] public section
namespace Thin
open Zebra

/-- Read each integer in base 4096 from the least significant digit.
    The entries are zero-based row-major cell numbers. The second
table records visit indices, with arbitrary values on unused cells. -/
structure WalkCode where
  seq : Nat
  index : Nat

namespace WalkCode
variable (P : WalkCode) {r h n m i : Nat} {cyc : Bool}

def digit (z i : Nat) := (z >>> (12*i)) % 4096

def x (i : Nat) := digit P.seq i

def legal (r n u v : Nat) : Bool :=
  let dist := fun (a b d : Nat) => a+d==b || b+d==a
  (dist (u/n) (v/n) r && dist (u%n) (v%n) (r+1)) ||
    (dist (u/n) (v/n) (r+1) && dist (u%n) (v%n) r)

def record (r h n m : Nat) (cyc : Bool) (i : Nat) : Bool :=
  (P.x i / n < h : Bool) && (digit P.index (P.x i) == i) &&
    (if i+1<m then legal r n (P.x i) (P.x (i+1))
     else if cyc then legal r n (P.x i) (P.x 0) else true)

def run (r h n m : Nat) (cyc : Bool) : Nat → Bool
  | 0 => true
  | i+1 => P.record r h n m cyc i && run r h n m cyc i

theorem atIndex {j : Nat} (v : P.run r h n m cyc j = true) (l : i<j) :
    P.record r h n m cyc i = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [run,Bool.and_eq_true] at v
    by_cases e : i=j
    · exact e.symm ▸ v.1
    exact ih v.2 (by omega)

theorem read (width : 0<n) (v : P.run r h n m cyc m = true) :
    ∃ f : Fin m → Cell h n, IsPath (Leap r) f ∧ (cyc=true → 3≤m → Closes (Leap r) f) := by
  have get (i : Fin m) := P.atIndex v i.isLt
  simp only [record,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at get
  let f : Fin m → Cell h n := fun i =>
    (⟨P.x i.val/n,(get i).1.1⟩,⟨P.x i.val%n,Nat.mod_lt _ width⟩)
  have edge (i j : Fin m) (t : legal r n (P.x i) (P.x j) = true) : Leap r (f i) (f j) := by
    simpa only [legal,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Leap,f,Gap] using t
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i j e
    have a : P.x i/n=P.x j/n := congrArg (fun p : Cell h n => p.1.val) e
    have b : P.x i%n=P.x j%n := congrArg (fun p : Cell h n => p.2.val) e
    have t := Nat.div_add_mod (P.x i) n
    rw [a,b,Nat.div_add_mod] at t
    apply Fin.ext
    rw [← (get i).1.2,t.symm,(get j).1.2]
  · intro i j e
    apply edge
    have := (get i).2
    rwa [ite_eq_left (show i.val+1<m by omega),← e] at this
  intro b big
  refine ⟨big,?_⟩
  intro i j e z
  apply edge
  have := (get i).2
  rwa [ite_eq_right (show ¬i.val+1<m by omega),ite_eq_left b,← z] at this

theorem openPath (width : 0<n) (v : P.run r h n m false m = true) :
    OpenAt r h n m := by
  obtain ⟨f,t,_⟩ := P.read width v
  exact ⟨f,t⟩

theorem cycle (width : 0<n) (big : 3≤m) (v : P.run r h n m true m = true) :
    ClosedAt r h n m := by
  obtain ⟨f,t,w⟩ := P.read width v
  exact ⟨f,t,w rfl big⟩

end WalkCode
end Thin
