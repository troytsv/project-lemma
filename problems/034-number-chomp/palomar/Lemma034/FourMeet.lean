module

public import Lemma034.FourParts

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f : Nat → Nat}
variable {Q : Quad} {Bv : Nat → Quad} {F : Nat → Nat → Nat}

def Clean (R : Pool) (d h : Nat) (Q : Quad) (f : Nat → Nat)
    (x : Nat) (l : List Nat) := ∀ z ∈ x::l, Fits R d h Q f z

theorem live (a : R i) : current R x l i ↔ ∀ z ∈ x::l, ¬link R z i :=
  ⟨fun t z w => (List.mem_cons.mp w).elim (fun e => e.symm ▸ t.2.1) (fun b => t.2.2 z b),
   fun t => ⟨a,t x (by simp),fun z w => t z (List.mem_cons_of_mem _ w)⟩⟩

namespace Regular
variable (v : Regular R U d h Q f) (s : Clean R d h Q f x l)
include v s

theorem samePlace (e : i=0 ∨ i=Q.w) (a : opened R d Q.k y) :
    current R x l (Q.a+i+y) ↔ current R x l (Q.b+i+f y) := by
  have c := v.same i e _ a
  by_cases j : R (Q.a+i+y)
  · rw [live j,live (c.mp j)]
    exact ⟨fun g z t b => g z t (((s z t).same i e y a j).mpr b),
      fun g z t b => g z t (((s z t).same i e y a j).mp b)⟩
  exact iff_of_false (fun t => j t.1) (fun t => j (c.mpr t.1))

theorem sameNum (e : i=0 ∨ i=Q.w) :
    num d (extra R d Q.k x l (Q.a+i))=num d (extra R d Q.k x l (Q.b+i)) := by
  apply Nat.le_antisymm
  · apply Box.inject (fun a b => f a=b)
    · intro y _ t
      have g := (v.inv _ t.1).1
      exact ⟨_,g.1,⟨g,(v.samePlace s e t.1).mp t.2⟩,rfl⟩
    intro j _ _ a _ t r b _ c y
    rw [← (v.inv a t.1).2,r,← y,(v.inv b c.1).2]
  apply Box.inject (fun a b => f a=b)
  · intro y _ t
    obtain ⟨g,b⟩ := v.inv _ t.1
    exact ⟨_,g.1,⟨g,(v.samePlace s e g).mpr (by rw [b];exact t.2)⟩,rfl⟩
  intro j _ _ a _ t r b _ c y
  rw [← (v.inv a t.1).2,r,← y,(v.inv b c.1).2]

theorem untouched (a : corner Q i) (e : i≠Q.a) :
    current R x l (i+Q.k) :=
  (live (v.usable _ a).2).mpr fun z t => (s z t).outside _ a e

end Regular
end Chomp.Marks4
