module

public import Lemma034.BandGames

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}
variable {J g : Nat} {T G : Pool}

namespace Layout
variable (t : Layout E W T J g)
include t

theorem allOpenings (v0 : m%2=0) (s : 78*J+g≤m)
    (u : Omission E W T G g P Y) (o : num (6*J) T%2=1)
    (z : RobustRows (bands J E W) (54*J) (24*J+g) (panes (24*J) P))
    (deck : Garden.Deck (game J m E W) (apery (game J m E W) m)
      A C D X M (2*m+78*J+g) f)
    (code : Match.Encodes (game J m E W) X C (2*m+78*J+g) a K.net v) :
    ((∃ x, 0<x ∧ game J m E W x ∧ ∃ l, ∀ k, l≤k → ¬can (game J m E W) k [x]) ↔
        K.kayles K.n (fun i => i<K.n)) ∧
    ((0<m ∧ game J m E W m ∧ ∃ l, ∀ k, l≤k → ¬can (game J m E W) k [m]) ↔
        K.kayles K.n (fun i => i<K.n)) := by
  rw [show 2*m+78*J+g=endAt m (54*J) (24*J+g) by unfold endAt; omega] at deck code
  exact allMoves (t.base v0 s) (t.plan u) z (by rwa [t.number]) deck code
end Layout
end Chomp.Band
