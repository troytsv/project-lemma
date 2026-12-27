module

public import Lemma034.Crown

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W : Pool} {m N x y p q i j k z t h : Nat}

def Clears (S : Pool) (N x : Nat) := ∀ i, N≤i → above S x i

def Aligned (S : Pool) := ∀ i, i%2=0 → S (i+1) → S i ∧ S (i+2)

structure Rail (S : Pool) (m N : Nat) : Prop where
  g : Numerical S m
  wide : 2≤m
  limit : m<N
  even : N%2=0
  early : Clears S N m
  sides : Aligned S

def Paired (U : Pool) (N : Nat) :=
  ∀ i, N≤i → i%2=0 → (U i ↔ U (i+1))

def Untouched (S U : Pool) (N : Nat) :=
  (∀ i, U i → S i) ∧ (∀ i, i<N → S i → U i) ∧ Paired U N

theorem continuity (n : N%2=0) (r : ∀ i, N≤i → S i) (u : ∀ i, i<N → S i → i%2=0) :
    Aligned S := by
  intro i e t
  have x : N≤i := by
    by_cases b : i+1<N
    · have := u (i+1) b t;omega
    omega
  exact ⟨r i x,r _ (by omega)⟩

theorem duo (w : Aligned S) (s : x%2=0) (e : j%2=0) :
    (above S x j ∨ above S (x+1) j) ↔
    (above S x (j+1) ∨ above S (x+1) (j+1)) := by
  constructor
  · rintro (⟨a,b,r⟩|⟨a,b,r⟩)
    · exact .inr ⟨a,b,by omega⟩
    have t := w (a-1) (by omega) (by rwa [show a-1+1=a by omega])
    exact .inr ⟨_,t.2,by omega⟩
  rintro (⟨a,b,r⟩|⟨a,b,r⟩)
  · have t := w (a-1) (by omega) (by rwa [show a-1+1=a by omega])
    exact .inl ⟨_,t.1,by omega⟩
  exact .inl ⟨a,b,by omega⟩

theorem Untouched.pair (u : Untouched S U N) (a : Aligned S) (w : N≤x)
    (e : x%2=0) : Untouched S (Cut S U x (x+1)) N := by
  refine ⟨fun _ p => u.1 _ p.1.1,?_,?_⟩
  · intro i l t
    refine ⟨⟨u.2.1 _ l t,?_⟩,?_⟩ <;> rintro ⟨_,_,_⟩ <;> omega
  intro i l p
  have b := u.2.2 i l p
  have r := duo a e p
  constructor
  · exact fun q =>
      ⟨⟨b.mp q.1.1,fun s => (r.mpr (.inl s)).elim q.1.2 q.2⟩,fun s => (r.mpr (.inr s)).elim q.1.2 q.2⟩
  exact fun q =>
    ⟨⟨b.mpr q.1.1,fun s => (r.mp (.inl s)).elim q.1.2 q.2⟩,fun s => (r.mp (.inr s)).elim q.1.2 q.2⟩

end Chomp.Fence
