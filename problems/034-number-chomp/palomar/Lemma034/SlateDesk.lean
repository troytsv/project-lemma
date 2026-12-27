module

public import Lemma034.SlateSite

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
def into (E : Pool) (f : Nat → Nat) (I : List Nat) :=
  (∀ i ∈ I, E (f i)) ∧ ∀ i ∈ I, ∀ j ∈ I, f i=f j → i=j

def reads (E C D : Pool) (f : Nat → Nat) (p : Nat) (R : List Nat) :=
  E p ∧ (∀ i ∈ tags, hits E p (f i) ↔ i∈R) ∧
  (∀ i, C i → (hits E p i ↔ 9∈R)) ∧ (∀ i, D i → (hits E p i ↔ 10∈R))

def reaches (E U : Pool) (p : Nat) := ∃ i, U i ∧ hits E p i
def fullRow (E U : Pool) (p : Nat) := ∀ i, U i → hits E p i
def simple (E U : Pool) (p : Nat) := ∀ i j, U i → U j → hits E p i → hits E p j → i=j

structure Roster (E T C D : Pool) (J : Nat) (f g w : Nat → Nat) : Prop where
  pos : into T f tags
  table : ∀ i, T i ↔ see f tags i ∨ C i ∨ D i
  wc : apart (see f tags) C
  wd : apart (see f tags) D
  cd : apart C D
  cnt : num (6*J) C%2=1
  dnt : num (6*J) D%2=1
  total : num (6*J) E%2=0
  has : ∀ R ∈ ports, ∃ p, reads E C D f p R
  all : ∀ p, E p → reaches E (see f tags) p → ∃ R ∈ ports, reads E C D f p R
  sides : ∀ p, E p → ¬reaches E (see f tags) p → reaches E C p → ¬reaches E D p
  mark : into E g ink
  alone : ∀ i ∈ ink, ∀ j ∈ tags, hits E (g i) (f j) ↔ i=j
  pair : ∀ p, E p → reaches E (see f tags) p → ¬see g ink p →
    E (w p) ∧ w p≠p ∧ w (w p)=p ∧ ¬see g ink (w p) ∧
    ∀ i ∈ tags, hits E p (f i) ↔ hits E (w p) (f i)

structure Ordinary (E C D X M : Pool) (f h : Nat → Nat) : Prop where
  active : ∀ p, X p → E p ∧ ¬reaches E (see f tags) p ∧ ¬reaches E D p
  priv : ∀ p, M p → E p ∧ ¬X p ∧ ¬reaches E (see f tags) p ∧
    simple E C p ∧ simple E D p
  cover : ∀ p, E p → ¬reaches E (see f tags) p → ¬X p →
    fullRow E C p ∨ fullRow E D p ∨ M p
  pair : ∀ p, M p → M (h p) ∧ p≠h p ∧ h (h p)=p ∧
    ∀ i, C i ∨ D i → (hits E p i ↔ hits E (h p) i)

theorem push_read {n : Nat} : see (push n f) L=shift n (see f L) := by
  funext x
  apply propext
  exact ⟨fun ⟨i,b,e⟩ => ⟨_,⟨i,b,rfl⟩,e.symm⟩,fun ⟨_,⟨i,b,rfl⟩,e⟩ => ⟨i,b,e.symm⟩⟩

theorem sameShift {n : Nat} (a : apart U V) :
    apart (shift n U) (shift n V) := by
  rintro _ ⟨i,b,rfl⟩ h
  exact a i b (shift_test.mp h)

namespace Roster
variable (u : Roster E T C D J f g w)
include u
theorem left : subset C T := fun i c => (u.table i).mpr (.inr (.inl c))
theorem right : subset D T := fun i c => (u.table i).mpr (.inr (.inr c))
theorem inT : subset (see f tags) T := fun i c => (u.table i).mpr (.inl c)
end Roster
end Chomp.Table
