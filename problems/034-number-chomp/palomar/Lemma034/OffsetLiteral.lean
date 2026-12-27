module

public import Lemma034.OffsetType

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

theorem allMoves (w : Base S R m d h) (j : Plan R d h P Y) (z : RobustRows R d h P)
    (o : num d (target R)%2=1)
    (g : Garden.Deck S (apery S m) W C D X M (endAt m d h) f)
    (u : Match.Encodes S X C (endAt m d h) a K.net v) :
    ((∃ x, 0<x ∧ S x ∧ ∃ l, ∀ k, l≤k → ¬can S k [x]) ↔
        K.kayles K.n (fun i => i<K.n)) ∧
    ((0<m ∧ S m ∧ ∃ l, ∀ k, l≤k → ¬can S k [m]) ↔
        K.kayles K.n (fun i => i<K.n)) := by
  have n := w.certified j z o
  have c := w.free j g (u.solo g.first)
  have res := Match.first n w.exposed g c u
  exact ⟨res.1,(n.complete w.exposed (g.bits w.numerical (a:=a) ⟨u.solo g.first,c⟩)).symm.trans res.1⟩

theorem exactData (w : Base S R m d h) :
    Numerical S m ∧ ¬S (m+d-1) ∧ (∀ x, m+d≤x → S x) ∧
    num (2*m+d+h) (Atom S)+num d (target R)=m ∧
    num (m+d) (PF S) + num d (engaged R)+1=m ∧
    (∀ x, Atom S x → x<2*m+d+h) ∧ (∀ x, PF S x → x<m+d) := by
  refine ⟨w.numerical,w.conductor.1,w.tail,w.count,w.typeCount,?_,?_⟩
  · intro x u
    exact Nat.lt_of_not_ge fun v => by
      have := under u w.numerical.basic (w.rail.early _ v)
      have := w.rail.limit
      unfold endAt at *
      omega
  exact fun _ t => Nat.lt_of_not_ge fun v => t.1 (w.tail _ v)
end Chomp.Band
