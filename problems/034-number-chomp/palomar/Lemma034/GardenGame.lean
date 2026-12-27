module

public import Lemma034.GardenIdle

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
variable {X M : Pool} {f : Nat → Nat}
def gone (A : Pool) (x : Nat) : Pool := fun i => A i ∧ i≠x

def win (S : Pool) (N : Nat) : Nat → Pool → Pool → Prop
  | 0, _, _ => False
  | k+1, X, E => ∃ x, x<N ∧ X x ∧ num N (remove S E x)%2=1 ∧
      ¬win S N k (gone X x) (remove S E x)

def cold (S : Pool) (N : Nat) (X E : Pool) := ¬win S N N X E

theorem steady (S E : Pool) (u : num N A≤k) (v : num N A≤i) :
    win S N k A E ↔ win S N i A E := by
  induction k generalizing i A E with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [win,win]
      exact ⟨False.elim,fun ⟨_,e,a,_⟩ => no_value a e (by omega)⟩
  | succ k ih =>
    cases i with
    | zero =>
      rw [win,win]
      exact ⟨fun ⟨_,e,a,_⟩ => no_value a e (by omega),False.elim⟩
    | succ i =>
      have eq (x : Nat) (a : x<N) (t : A x) :
          win S N k (gone A x) (remove S E x) ↔ win S N i (gone A x) (remove S E x) := by
        have := take_one (V:=gone A x) a t (fun _ _ => Iff.rfl)
        exact ih _ (by omega) (by omega)
      rw [win,win]
      exact ⟨fun ⟨x,a,t,r,w⟩ => ⟨x,a,t,r,fun b => w ((eq x a t).mpr b)⟩,
        fun ⟨x,a,t,r,w⟩ => ⟨x,a,t,r,fun b => w ((eq x a t).mp b)⟩⟩

theorem cold_rule (S : Pool) (N : Nat) (X E : Pool) :
    cold S N X E ↔ ¬∃ x, x<N ∧ X x ∧ num N (remove S E x)%2=1 ∧
      cold S N (gone X x) (remove S E x) := by
  have a := splitAll N X
  unfold cold
  rw [steady S E (show num N X≤N by omega) (show num N X≤N+1 by omega),win]

def live (U X : Pool) : Pool := fun i => X i ∧ U i

structure Deck (S V W C D X M : Pool) (N : Nat) (f : Nat → Nat) : Prop where
  site : Pattern S W C D N
  frame : Stand S V W C D C D N
  first : num N C%2=1
  other : num N D%2=1
  vars : ∀ p, X p → low S V p ∧ ignores S W p ∧ ignores S D p
  extra : ∀ p, M p → low S V p ∧ ¬X p ∧ ignores S W p ∧
    plain S C p ∧ plain S D p
  exhaust : ∀ p, low S V p → ¬underTop S W p → ¬X p →
    clears S C p ∨ clears S D p ∨ M p
  twins : ∀ p, M p → M (f p) ∧ p≠f p ∧ f (f p)=p ∧
    ∀ i, C i ∨ D i → (above S p i ↔ above S (f p) i)

structure Flow (S U V W C D E M : Pool) (N : Nat) (f : Nat → Nat) : Prop where
  mark : Stand S U W C D E D N
  inc : subset U V
  odd : num N E%2=1
  mates : ∀ p, M p → U p → U (f p)

end Chomp.Garden
