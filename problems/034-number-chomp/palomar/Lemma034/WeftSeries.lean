module

public import Lemma034.WeftLoad

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
structure SeriesData (R U A B : Pool) (J h n w : Nat) (D : Nat → Quad)
    (F : Nat → Nat → Nat) (M : Nat → Nat → Int) : Prop where
  atRow : ∀ i, i<n → Hue R U A B J h (D i) (F i) (M i)
  paid : ∀ i, A i → singular n (toll F M i)
  second : ∀ i, B i → formed A B n F M i
  spaced : ∀ i j, i<j → j<n → (D i).b+(D i).w<(D j).a
  size : ∀ i, i<n → (D i).w=w
  near : ∀ i, i<n → adjacent A w (F i)

namespace SeriesData
variable (p : SeriesData R U A B J h n w D F M)
include p

theorem extra (t : B z) : num n (toll F M z)≤2 := by
  rcases p.second _ t with ⟨x,y,a,b,rfl⟩|⟨a,x,y,r,s,u,e,w⟩
  · refine Nat.le_trans (doubleBound ?_) (Nat.add_le_add
      (oneCost (p.paid _ a)) (oneCost (p.paid _ b)))
    intro i j k
    by_cases q : quietAt (F i) (M i) x
    · right
      intro r
      apply k
      have v := p.atRow _ j
      have g := v.linear _ _ _ _ a (.inr (.inl b)) (.inr (.inr t)) (.inl rfl) rfl
      have := v.zero
      unfold quietAt at q r ⊢
      constructor <;> omega
    exact .inl q
  refine Nat.le_trans (doubleBound ?_) (Nat.add_le_add
    (oneCost (p.paid _ r)) (oneCost w))
  intro i j k
  by_cases q : quietAt (F i) (M i) a
  · right
    intro d
    apply k
    have v := p.atRow _ j
    have g := v.linear _ _ _ _ r (.inr (.inr t)) (.inr (.inl s))
      (.inr (.inr u)) (by omega)
    unfold quietAt at q ⊢
    constructor <;> omega
  exact .inl q

theorem rack (x : 0<n) : Family R U A B J h n D F M := by
  refine ⟨(p.atRow _ x).plane,p.atRow,fun i t => oneCost (p.paid i t),fun _ => p.extra,p.spaced,?_⟩
  intro i j i' j' a b c e r s a' b' c' e' g k q
  have := p.size _ i'
  have := p.size _ j'
  have := p.near i i' a b c e a' b' c' e' (by omega) (by omega)
  omega

end SeriesData
end Chomp.Repeat
