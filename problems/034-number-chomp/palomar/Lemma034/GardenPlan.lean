module

public import Lemma034.GardenMatch

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
def Built (W C D : Pool) (N : Nat) :=
  ∀ i, W i ∨ C i ∨ D i → i<N

def subset (A B : Pool) := ∀ i, A i → B i

def clears (S A : Pool) (x : Nat) := ∀ i, A i → above S x i

def ignores (S A : Pool) (x : Nat) := ∀ i, A i → ¬above S x i

def whole (S A : Pool) (x r : Nat) :=
  (r=0 ∧ clears S A x) ∨ (r=1 ∧ ignores S A x)

def Twin (S W : Pool) (N : Nat) (e : Nat) :=
  ∃ A B, apart A B ∧ apart (support S A) (support S B) ∧ Shared S A ∧
    Shared S B ∧ (∀ i, W i ↔ A i ∨ B i) ∧ EqualKind S A B N ∧
    e=(num N (support S A)+num N (support S B))%2

def Mixed (S W : Pool) (N : Nat) :=
  ∃ A B, apart A B ∧ apart (support S A) (support S B) ∧ Shared S A ∧
    Shared S B ∧ (∀ i, W i ↔ A i ∨ B i) ∧ num N A%2=1 ∧ num N B%2=0

def Adjust (S W : Pool) (N : Nat) :=
  ∃ x p r, W x ∧ Atom S p ∧ (∀ i, W i → (above S p i ↔ i=x)) ∧
    Twin S (fun i => W i ∧ i≠x) N r

def Aim (S W : Pool) (N r : Nat) :=
  Twin S W N r ∨ (r=0 ∧ Shared S W ∧ num N W%2=0)

def Repairs (S W C D : Pool) (N : Nat) :=
  ∀ x, W x → ∀ r, r<2 → ∃ p, Atom S p ∧ clears S C p ∧ clears S D p ∧
    (∃ i, W i ∧ i≠x ∧ above S p i) ∧
    Aim S (remove S (fun i => W i ∧ i≠x) p) N r

def Barrier (S W C D : Pool) (N p : Nat) :=
  (∃ x, W x ∧ ignores S C p ∧ ignores S D p ∧ (∀ i, W i → (above S p i ↔ i=x))) ∨
  (∃ a b, whole S C p a ∧ whole S D p b ∧
    Shared S (un (remove S W p) (un C D)) ∧
    (num N (remove S W p)+a+b)%2=1) ∨
  (clears S C p ∧ clears S D p ∧ (Mixed S (remove S W p) N ∨ Adjust S (remove S W p) N))

structure Pattern (S W C D : Pool) (N : Nat) : Prop where
  wc : apart W C
  wd : apart W D
  cd : apart C D
  repair : Repairs S W C D N
  wall : ∀ x, support S W x → Barrier S W C D N x
  left : ∃ p, Atom S p ∧ clears S C p ∧ ignores S (un W D) p
  right : ∃ p, Atom S p ∧ clears S D p ∧ ignores S (un W C) p
  even : num N (support S W)%2=0
  sides : ∀ p, Atom S p → ¬underTop S W p → underTop S C p → ¬underTop S D p

def layout (S U W E F : Pool) := ∀ i, High S U i ↔ W i ∨ E i ∨ F i

structure Stand (S U W C D E F : Pool) (N : Nat) : Prop where
  d : Down S U N
  r : Row S U
  h : layout S U W E F
  c : subset E C
  f : subset F D

theorem ignores.eq (v : ignores S C x) : remove S C x=C :=
  nocut (by rintro ⟨i,a,b⟩; exact v i a b)

theorem ignores.n (v : ignores S C x) : ¬underTop S C x :=
  fun ⟨i,a,b⟩ => v i a b

theorem ignores.sub (v : ignores S C x) (e : subset E C) : ignores S E x :=
  fun i h => v i (e i h)

theorem clears.sub (v : clears S C x) (e : subset E C) : clears S E x :=
  fun i h => v i (e i h)

theorem clears.null (v : clears S C x) : num N (remove S C x)=0 :=
  zcount _ fun i a => a.2 (v i a.1)

theorem whole.count (v : whole S C x k) (e : subset E C) (w : num N E%2=1) :
    num N (remove S E x)%2=k := by
  rcases v with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [(h.sub e).null]
  · rwa [(h.sub e).eq]

theorem layout.cut (v : layout S U W E F) (p : Nat) :
    layout S (remove S U p) (remove S W p) (remove S E p) (remove S F p) := by
  intro i
  rw [high_after,v]
  exact or_and_right.trans (or_congr Iff.rfl or_and_right)

theorem layout.w (v : layout S U W E F) : loc S U W := fun i a => (v i).mpr (.inl a)
theorem layout.e (v : layout S U W E F) : loc S U E := fun i a => (v i).mpr (.inr (.inl a))
theorem layout.f (v : layout S U W E F) : loc S U F := fun i a => (v i).mpr (.inr (.inr a))

end Chomp.Garden
