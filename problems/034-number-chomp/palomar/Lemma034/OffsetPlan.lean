module

public import Lemma034.OffsetCounts

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

def panes (m : Nat) (P : Bool → Pool) : Bool → Pool := fun b => shift m (P b)

structure Plan (R : Pool) (d h : Nat) (P Y : Bool → Pool) : Prop where
  apart : ∀ b i, Y b i → ¬Y (!b) i
  existsRow : ∀ b, ∃ p, P b p
  labels : ∀ b p, P b p → first R h p
  miss : ∀ b p, P b p → ∀ i, target R i → (¬link R p i ↔ Y b i)
  resolve : ∀ i, i<d+h → ∃ p, first R h p ∧ ¬link R p i ∧
    ∃ b, ∀ k, target R k → Y b k → link R p k

namespace Base
variable (w : Base S R m d h) (u : Plan R d h P Y)
include w

theorem early (v : first R h p) : p<m := by
  have := w.pad
  have := w.lt
  have := v.2.2
  omega

include u

theorem panels : Panels S m (endAt m d h) (panes m P) (panes (2*m) Y) where
  rail := w.rail
  cap := w.limit
  disjoint := by
    rintro b i ⟨j,v,rfl⟩ t
    exact u.apart b j v (shift_test.mp t)
  nonempty := by
    intro b
    obtain ⟨p,l⟩ := u.existsRow b
    exact ⟨_,p,l,rfl⟩
  valid := by
    rintro b i ⟨j,v,rfl⟩
    have t := u.labels b j v
    exact ⟨w.atom t.1 (w.early t),by have := t.2.1; omega⟩
  miss := by
    rintro b p ⟨j,v,rfl⟩ i s
    obtain ⟨e,z,rfl⟩ := w.tops.mp s
    unfold panes
    rw [shift_test,w.compareLow (w.early (u.labels _ _ v))]
    exact u.miss _ _ v _ z

theorem resolve (v : High S S y) (bd : y<endAt m d h) :
    ∃ x, trigger S m (endAt m d h) x ∧ ¬above S x y ∧
    ∃ b, ∀ i, ¬side S m (apery S x) (panes (2*m) Y) b i := by
  obtain ⟨a,c,_,_,rfl⟩ := w.high.mp v
  obtain ⟨p,z,j,b,s⟩ := u.resolve (a+c) (by unfold endAt at bd; omega)
  refine ⟨m+p,w.cut.mpr ⟨p,z,rfl⟩,fun l => j ((w.compareLow (w.early z)).mp l),b,?_⟩
  rintro i ⟨u,t⟩
  obtain ⟨e,k,rfl⟩ := w.tops.mp (u.orig (cleared w.numerical (w.clears.mpr
    (Nat.add_le_add_left z.2.2 m))))
  exact u.1.1.1.2 ((w.compareLow (w.early z)).mpr (s _ k (shift_test.mp t)))

end Base
end Chomp.Band
