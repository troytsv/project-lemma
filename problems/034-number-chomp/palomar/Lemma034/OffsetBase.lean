module

public import Lemma034.MatchLiteral

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

def build (R : Pool) (m : Nat) : Pool :=
  fun x => x=0 ∨ ∃ a, R a ∧ x=m+a

def target (R : Pool) : Pool :=
  fun e => (∃ p q, R p ∧ R q ∧ e=p+q) ∧ ¬R e

def first (R : Pool) (h : Nat) : Pool := fun p => R p ∧ 0<p ∧ p≤h
def link (R : Pool) (p e : Nat) := ∃ q, R q ∧ e=p+q

abbrev endAt (m d h : Nat) := 2*m+d+h

structure Base (S R : Pool) (m d h : Nat) : Prop where
  form : S = build R m
  zero : R 0
  full : ∀ i, d≤i → R i
  thin : ∀ i, i<d → R i → i%2=0
  me : m%2=0
  de : d%2=0
  he : h%2=0
  lt : h<d
  pad : d+h≤m
  short : ∀ p q, R p → R q → ¬R (p+q) → p≤h

namespace Base
variable (w : Base S R m d h)
include w

theorem two : 2≤m := by
  have := w.lt
  have := w.de
  have := w.pad
  omega

theorem pieces (p : S x) : x=0 ∨ ∃ a, R a ∧ x=m+a := by rw [w.form] at p; exact p

theorem atOffset (x : Nat) : S (m+x) ↔ R x := by
  constructor
  · intro p
    have := w.two
    rcases w.pieces p with u | ⟨a,u,e⟩
    · omega
    rwa [show x=a by omega]
  intro p
  rw [w.form]
  exact .inr ⟨x,p,rfl⟩

theorem tail (x : Nat) (l : m+d ≤ x) : S x := by
  rw [show x=m+(x-m) by omega]
  exact (w.atOffset _).mpr (w.full _ (by omega))

theorem conductor : ¬S (m+d-1) ∧ ∀ x, m+d≤x → S x := by
  refine ⟨?_,w.tail⟩
  intro p
  have := w.lt
  have := w.de
  have := w.two
  rcases w.pieces p with a | ⟨a,u,e⟩
  · omega
  have := w.thin a (by omega) u
  omega

theorem numerical : Numerical S m := by
  have := w.two
  have := w.pad
  refine ⟨?_,?_,?_,?_,⟨m+d,w.tail⟩⟩
  · rw [w.form]
    exact .inl rfl
  · intro a b u v
    rcases w.pieces u with rfl | ⟨i,_,e⟩
    · rwa [Nat.zero_add]
    rcases w.pieces v with rfl | ⟨j,_,e'⟩
    · exact u
    exact w.tail _ (by omega)
  · exact ⟨(w.atOffset 0).mpr w.zero,by omega⟩
  rintro a ⟨p,q⟩
  rcases w.pieces p with e | ⟨i,_,e⟩ <;> omega

theorem aligned : Aligned S := by
  intro i e u
  have := w.me
  have := w.de
  rcases w.pieces u with q | ⟨a,v,t⟩
  · omega
  by_cases y : a<d
  · have := w.thin a y v
    omega
  exact ⟨w.tail _ (by omega),w.tail _ (by omega)⟩

theorem limit : endAt m d h ≤ 3*m := by
  have := w.pad
  unfold endAt
  omega

theorem clears : Clears S (endAt m d h) x ↔ x≤m+h := by
  constructor
  · intro g
    apply Nat.le_of_not_gt
    intro t
    have := w.two
    have := w.lt
    obtain ⟨y,v,e⟩ := g (x+(m+d-1)) (by unfold endAt; omega)
    exact w.conductor.1 (by rwa [show m+d-1=y by omega])
  intro u i l
  unfold endAt at l
  exact ⟨i-x,w.tail _ (by omega),by omega⟩

theorem rail : Rail S m (endAt m d h) := by
  have := w.two
  have := w.de
  have := w.he
  exact ⟨w.numerical,w.two,by unfold endAt; omega,by unfold endAt; omega,
    w.clears.mpr (by omega),w.aligned⟩

theorem shortTarget (u : target R i) : i<d :=
  Nat.lt_of_not_ge fun v => u.2 (w.full _ v)

end Base
end Chomp.Band
