module

public import Lemma034.TintDomain

@[expose] public section

namespace Chomp.Sparse
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
theorem Range.classify (u : Range R A B J h) (a : small A B x) :
    x=0 ∨ (24*J<x ∧ x<26*J) ∨ 49*J<x ∧ x<51*J :=
  a.imp_right (fun z => z.imp (fun j => (u.label x j).2) (u.band x))

theorem Range.point (u : Range R A B J h) (a : A x) :
    ext R J Q x :=
  ⟨by have := (u.label _ a).2.2;omega,.inl (u.label _ a).1⟩

theorem ac (q : i=0 ∨ i=Q.w) : corner Q (Q.a+i) :=
  q.elim (fun t => .inl (by omega)) (fun t => .inr (.inl (by omega)))

theorem bc (q : i=0 ∨ i=Q.w) : corner Q (Q.b+i) :=
  q.elim (fun t => .inr (.inr (.inl (by omega)))) (fun t => .inr (.inr (.inr (by omega))))

theorem point (u : rim Q i) : corner Q i := u.imp_right (fun t => .inr (.inl t))

end Chomp.Sparse
