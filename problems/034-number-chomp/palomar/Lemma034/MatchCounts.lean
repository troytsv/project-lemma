module

public import Lemma034.GardenLiteral
public import Lemma034.ClosedOut

@[expose] public section

namespace Chomp.Match
open Numbers Box Series Actual Garden
variable {S U V A B C D E W X M Z H : Pool} {m N x y i j k a p q t : Nat}
variable {f v : Nat → Nat} {K : Chain.Arena} {G : Chain.Net}
def sees (S E : Pool) (x : Nat) : Pool := fun i => E i ∧ above S x i

def countBoth (S E : Pool) (x y : Nat) : Pool :=
  fun i => E i ∧ above S x i ∧ above S y i

theorem hit_count (S E : Pool) (N x : Nat) :
    num N (sees S E x)+num N (remove S E x)=num N E := splitNum N E (above S x)

theorem hits_after (S E : Pool) (N x y : Nat) :
    num N (countBoth S E x y)+num N (sees S (remove S E y) x)=num N (sees S E x) := by
  apply add2
  · exact fun i a b => b.1.2 a.2.2
  intro i
  constructor
  · intro t
    by_cases h : above S y i
    · exact .inl ⟨t.1,t.2,h⟩
    exact .inr ⟨⟨t.1,h⟩,t.2⟩
  exact fun h => h.elim (fun a => ⟨a.1,a.2.1⟩) (fun b => ⟨b.1.1,b.2⟩)

theorem turn (a : num N E%2=1) (b : num N (remove S E y)%2=1) (x : Nat) :
    num N (remove S (remove S E y) x)%2=1 ↔
    (num N (remove S E x)%2=1 ↔ ¬ num N (countBoth S E x y)%2=1) := by
  have := hits_after S E N x y
  have := hit_count S E N x
  have := hit_count S (remove S E y) N x
  omega

def between (S E : Pool) (N : Nat) (G : Chain.Net) (v : Nat → Nat) (W : Pool) :=
  ∀ i j, i<G.n → j<G.n → W i → W j → i≠j →
    (num N (countBoth S E (v i) (v j))%2=1 ↔ G.link i j)

def sparse (S E : Pool) (n : Nat) (v : Nat → Nat) (W : Pool) :=
  ∀ i j k, i<n → j<n → k<n → W i → W j → W k → i≠j → i≠k → j≠k →
    ∀ t, countBoth S E (v i) (v j) t → ¬above S (v k) t

def numbered (n N : Nat) (v : Nat → Nat) :=
  (∀ i, i<n → v i<N) ∧ ∀ i j, i<n → j<n → v i=v j → i=j

def maps (X W : Pool) (n : Nat) (v : Nat → Nat) :=
  ∀ p, X p ↔ ∃ i, i<n ∧ W i ∧ p=v i

structure Fits (S X E W : Pool) (N : Nat) (G : Chain.Net) (v : Nat → Nat) : Prop where
  labels : numbered G.n N v
  image : maps X W G.n v
  odd : num N E%2=1
  moves : ∀ i, i<G.n → W i → (num N (remove S E (v i))%2=1 ↔ G.lit W i)
  edges : between S E N G v W
  small : sparse S E G.n v W

end Chomp.Match
