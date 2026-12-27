module

public import Lemma034.OffsetPlan

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

def offsets (m : Nat) (l : List Nat) := l.map fun x => x-m

def spareMoves (R : Pool) (l : List Nat) :=
  ∀ p ∈ l, R p ∧ 0<p

def current (R : Pool) (x : Nat) (l : List Nat) : Pool :=
  fun i => R i ∧ ¬link R x i ∧ ∀ p ∈ l, ¬link R p i

def meet (R : Pool) (x : Nat) (l : List Nat) (p : Nat) : Pool :=
  fun i => current R x l i ∧ link R p i

def separates (R : Pool) (f v : Nat → Nat) (i j : Nat) :=
  ¬(link R (f j) i ↔ link R (v j) i)

def RobustRows (R : Pool) (d h : Nat) (P : Bool → Pool) :=
  ∀ x, first R h x → ∀ l, spareMoves R l → l.length≤3 →
  ∀ b, ∃ (n : Nat) (f v : Nat → Nat), 3*(num d (target R)+1)<n ∧
    (∀ j, j<n → P b (f j) ∧ f j≠x ∧ f j∉l ∧ P b (v j) ∧ v j≠x ∧ v j∉l ∧
      num (d+h) (meet R x l (f j))%2 ≠ num (d+h) (meet R x l (v j))%2) ∧
    ∀ i, i<d+h → R i → num n (separates R f v i)≤3

theorem avoid (u : p∉offsets m l) : m+p∉l :=
  fun v => u (List.mem_map.mpr ⟨m+p,v,by omega⟩)

namespace Base
variable (w : Base S R m d h)
include w

theorem sublist (u : sideMoves S m l) : spareMoves R (offsets m l) := by
  intro p z
  obtain ⟨y,b,e⟩ := List.mem_map.mp z
  obtain ⟨a,c⟩ := u _ b
  obtain ⟨j,g,v⟩ := w.lower a.1
  change y-m=p at e
  exact ⟨by rwa [show p=j by omega],by omega⟩

theorem moveLink (s : R i) (a : Atom S y) : above S y (2*m+i) ↔ link R (y-m) i := by
  obtain ⟨p,_,rfl⟩ := w.lower a.1
  have v : High S S (2*m+i) := (w.spills.mpr ⟨i,s,rfl⟩).1
  rw [show m+p-m=p by omega]
  exact w.compare (fun e => v.2 (e ▸ a))

theorem moveList (s : R i) (u : sideMoves S m l) :
    (∀ y ∈ l, ¬above S y (2*m+i)) ↔ ∀ p ∈ offsets m l, ¬link R p i := by
  constructor
  · intro g p v
    obtain ⟨y,e,rfl⟩ := List.mem_map.mp v
    exact fun c => g _ e ((w.moveLink s (u _ e).1).mpr c)
  intro g y e c
  exact g _ (List.mem_map.mpr ⟨y,e,rfl⟩) ((w.moveLink s (u _ e).1).mp c)

end Base
end Chomp.Band
