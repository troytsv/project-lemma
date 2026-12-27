module

public import Lemma034.MatchInput

@[expose] public section

namespace Chomp.Match
open Numbers Box Series Actual Garden
variable {S U V A B C D E W X M Z H : Pool} {m N x y i j k a p q t : Nat}
variable {f v : Nat → Nat} {K : Chain.Arena} {G : Chain.Net}
theorem first {T R : Bool → Pool} (n : Fence.Net S m N T R) (e : Fence.Exposed S m N)
    (d : Deck S (apery S m) W C D X M N f)
    (s : ∃ i, M i ∧ Fence.Spare S (apery S m) i)
    (r : Encodes S X C N a K.net v) :
    ((∃ x, starts S x) ↔ K.kayles K.n K.board) ∧
    (¬can S N [m] ↔ K.kayles K.n K.board) := by
  have h := Garden.transfer n e d (a:=a) ⟨r.solo d.first,s⟩
  have z := kayles r d.first (d.frame.d.bd (d.vars _ r.key).1.2)
  exact ⟨h.1.trans z,h.2.trans z⟩

theorem source0 (K : Chain.Arena) (A : Pool) : ¬K.kayles 0 A := id

theorem sourceMove (K : Chain.Arena) (k : Nat) (A : Pool) :
    K.kayles (k+1) A ↔ ∃ i, i<K.n ∧ A i ∧
      ¬K.kayles k (fun j => A j ∧ j≠i ∧ ¬∃ e, e<K.m ∧
        ((i=K.vertex e false ∧ j=K.vertex e true) ∨
         (j=K.vertex e false ∧ i=K.vertex e true))) := Iff.rfl

theorem targetMove (S : Pool) (k : Nat) (l : List Nat) :
    can S (k+1) l ↔ ∃ y, 0<y ∧ (S y ∧ ∀ u ∈ l, u≤y → ¬S (y-u)) ∧
      ¬can S k (y::l) := Iff.rfl

theorem target0 (S : Pool) (l : List Nat) : ¬can S 0 l := id

end Chomp.Match
