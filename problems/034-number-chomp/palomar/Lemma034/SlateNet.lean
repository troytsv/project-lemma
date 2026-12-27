module

public import Lemma034.SlateDeck

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
def one (E C : Pool) (p : Nat) : Pool := fun i => C i ∧ hits E p i
def two (E C : Pool) (p q : Nat) : Pool := fun i => C i ∧ hits E p i ∧ hits E q i
def rest (E C : Pool) (a : Nat) : Pool := fun t => C t ∧ ¬hits E a t

structure Print (E X C : Pool) (J a : Nat) (Z : Chain.Net) (v : Nat → Nat) : Prop where
  key : X a
  bound : subset X E
  slots : ∀ i, i<Z.n → X (v i) ∧ v i≠a
  index : ∀ i j, i<Z.n → j<Z.n → v i=v j → i=j
  cover : ∀ p, X p → p≠a → ∃ i, i<Z.n ∧ p=v i
  dim : num (6*J) (one E C a)%2=0
  row : ∀ i, i<Z.n → num (6*J) (one E C (v i))%2=1
  head : ∀ i, i<Z.n → (num (6*J) (two E C (v i) a)%2=1 ↔ Z.head i)
  link : ∀ i j, i<Z.n → j<Z.n → i≠j →
    (num (6*J) (two E (rest E C a) (v i) (v j))%2=1 ↔ Z.link i j)
  small : ∀ i j k, i<Z.n → j<Z.n → k<Z.n → i≠j → i≠k → j≠k →
    ∀ t, two E (rest E C a) (v i) (v j) t → ¬hits E (v k) t

namespace Site
variable (l : Site S E W T J d m)
include l

theorem single (p' : E p) (t : subset C T) :
    Match.sees S (shift (top J m) C) (bot J m+p)=shift (top J m) (one E C p) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨i,e,rfl⟩,b⟩
    exact ⟨i,⟨e,(l.row p' (t _ e)).mp b⟩,rfl⟩
  rintro ⟨i,⟨e,b⟩,rfl⟩
  exact ⟨⟨i,e,rfl⟩,(l.row p' (t _ e)).mpr b⟩

theorem twice (p' : E p) (q' : E q) (t : subset C T) :
    Match.countBoth S (shift (top J m) C) (bot J m+p) (bot J m+q) =
      shift (top J m) (two E C p q) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨i,e,rfl⟩,b,c⟩
    exact ⟨i,⟨e,(l.row p' (t _ e)).mp b,(l.row q' (t _ e)).mp c⟩,rfl⟩
  rintro ⟨i,⟨e,b,c⟩,rfl⟩
  exact ⟨⟨i,e,rfl⟩,(l.row p' (t _ e)).mpr b,(l.row q' (t _ e)).mpr c⟩

theorem cut (p' : E p) (t : subset C T) :
    remove S (shift (top J m) C) (bot J m+p) = shift (top J m) (rest E C p) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨i,e,rfl⟩,b⟩
    exact ⟨i,⟨e,fun h => b ((l.row p' (t _ e)).mpr h)⟩,rfl⟩
  rintro ⟨i,⟨e,b⟩,rfl⟩
  exact ⟨⟨i,e,rfl⟩,fun h => b ((l.row p' (t _ e)).mp h)⟩

end Site
end Chomp.Table
