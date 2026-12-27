module

public import Lemma034.OffsetLiteral

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}
variable {J g : Nat} {T G : Pool}

def bands (J : Nat) (E W : Pool) : Pool :=
  fun i => i=0 ∨ shift (24*J) E i ∨ shift (48*J) W i ∨ 54*J≤i

def game (J m : Nat) (E W : Pool) := build (bands J E W) m

def hits (E : Pool) (p i : Nat) := ∃ q, E q ∧ i=p+q

structure Layout (E W T : Pool) (J g : Nat) : Prop where
  max : E g
  bd : ∀ i, E i → i≤g
  low : ∀ i, E i → 9*J<10*i ∧ 10*i<11*J ∧ i%2=0
  high : ∀ i, W i → 18*J<10*i ∧ 10*i<22*J ∧ i%2=0
  sums : ∀ i j, E i → E j → (T (i+j) ↔ ¬W (i+j))
  prescribed : ∀ i, T i → ∃ p q, E p ∧ E q ∧ i=p+q

namespace Layout
variable (t : Layout E W T J g)
include t

theorem edge : 9*J<10*g ∧ 10*g<11*J ∧ g%2=0 := t.low _ t.max

theorem positive : 0<J := by have := t.edge; omega

theorem tRange (u : T i) : 18*J<10*i ∧ 10*i<22*J := by
  obtain ⟨a,b,p,q,rfl⟩ := t.prescribed i u
  have := t.low _ p
  have := t.low _ q
  omega

theorem lowBand (b : i<24*J) : bands J E W (24*J+i) ↔ E i := by
  have := t.positive
  refine ⟨?_,fun u => .inr (.inl ⟨_,u,rfl⟩)⟩
  rintro (e|a|⟨p,_,e⟩|u)
  · omega
  · exact shift_test.mp a
  · omega
  omega

theorem highBand (b : i<6*J) : bands J E W (48*J+i) ↔ W i := by
  refine ⟨?_,fun u => .inr (.inr (.inl ⟨_,u,rfl⟩))⟩
  rintro (e|⟨p,u,e⟩|a|u)
  · omega
  · have := t.low _ u
    omega
  · exact shift_test.mp a
  omega

end Layout
end Chomp.Band
