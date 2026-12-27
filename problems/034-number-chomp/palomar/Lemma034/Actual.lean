module

public import Lemma034.Bits

@[expose] public section

/- Read back in terms of sequences of positive integers and actual differences.
   After the first move there is no infinite legal continuation. -/


namespace Chomp.Actual
open Numbers Box Series

def available (S : Nat → Prop) (history : List Nat) (y : Nat) :=
  S y ∧ ∀ x ∈ history, x≤y → ¬S (y-x)

def can (S : Nat → Prop) : Nat → List Nat → Prop
  | 0, _ => False
  | n+1, h => ∃ y, 0<y ∧ available S h y ∧ ¬can S n (y::h)

def starts (S : Nat → Prop) (x : Nat) :=
  0<x ∧ S x ∧ ∃ n : Nat, ∀ k, n≤k → ¬can S k [x]

variable {S : Pool} {F m x y k t : Nat} {history : List Nat}

theorem after : available S (x::history) = remove S (available S history) x := by
  funext z
  apply propext
  constructor
  · rintro ⟨c,u⟩
    refine ⟨⟨c,fun b h => u b (List.mem_cons_of_mem _ h)⟩,?_⟩
    rintro ⟨v,q,e⟩
    exact u x (by simp) (by omega) ((by omega : v=z-x) ▸ q)
  · rintro ⟨⟨c,u⟩,g⟩
    refine ⟨c,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|w
    · exact fun k q => g ⟨_,q,by omega⟩
    exact u _ w

theorem after_one (S : Pool) (x : Nat) : available S [x]=apery S x := by
  have base : available S []=S := by funext y; simp [available]
  rw [after,base,apery]

theorem result (g : Numerical S m)
    (bd : ∀ z, available S history z → z<t)
    (enough : num t (available S history)≤k) :
    can S k history ↔ ¬Losing S (available S history) := by
  induction k generalizing history with
  | zero =>
    have never (z : Nat) (u : safe (available S history) z) : False := by
      have l : one (available S history z) ≤ num t (available S history) :=
        piece (bd z u.1) (fun j => one (available S history j))
      rw [hit u.1] at l
      omega
    exact iff_of_false (fun h => h) (fun h => h (Losing.make (fun z a => (never z a).elim)))
  | succ k ih =>
    have move (z : Nat) (a : available S history z) :
        ¬can S k (z::history) ↔ Losing S (remove S (available S history) z) := by
      have b : ∀ i, available S (z::history) i → i<t := by
        rw [after]
        exact fun i k => bd i k.1
      have small : num t (available S (z::history)) < num t (available S history) := by
        rw [after]
        exact strict_size (fun _ h => h.1) a
          (fun h => h.2 ⟨_,g.zero,by omega⟩) (bd _ a)
      rw [ih b (by omega),Classical.not_not,after]
    rw [can,decisive g bd,Classical.not_not]
    constructor
    · rintro ⟨z,e,a,v⟩
      exact ⟨z,⟨a,by omega⟩,(move z a).mp v⟩
    · rintro ⟨z,⟨a,e⟩,v⟩
      exact ⟨z,by omega,a,(move z a).mpr v⟩

theorem horizon (g : Numerical S m) (h : Tail S F) (le : x+F+1≤k) :
    ¬can S k [x] ↔ Losing S (apery S x) := by
  have b : ∀ z, available S [x] z → z<x+F+1 := by
    rw [after_one]
    exact fun z a => Nat.lt_of_not_ge fun l => a.2 ⟨z-x,h _ (by omega),by omega⟩
  have u := splitAll (x+F+1) (available S [x])
  rw [result g b (by omega),Classical.not_not,after_one]

theorem opening (g : Numerical S m) (h : Tail S F) (x : Nat) :
    starts S x ↔ Win S x := by
  constructor
  · rintro ⟨u,b,n,p⟩
    exact ⟨⟨b,by omega⟩,(horizon g h (k:=n+(x+F+1)) (by omega)).mp (p _ (by omega))⟩
  · rintro ⟨⟨b,u⟩,p⟩
    exact ⟨by omega,b,x+F+1,fun _ k => (horizon g h k).mpr p⟩

end Chomp.Actual
