module

public import Lemma034.OffsetSpread

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

namespace Base
variable (w : Base S R m d h)
include w

theorem pair (u : Plan R d h P Y) :
    Spare S (apery S m) (m+d) ∧ Spare S (apery S m) (m+d+1) := by
  obtain ⟨p,t⟩ := u.existsRow true
  obtain ⟨_,a,b⟩ := u.labels _ _ t
  have := w.he
  have := w.pad
  rw [Nat.add_assoc m d 1]
  exact ⟨w.plenty (by omega) (by omega),w.plenty (by omega) (by omega)⟩

open Garden
omit w in
theorem untouched (d : Deck S U W C D X M N f) (p0 : Spare S U p)
    (q : W i ∨ C i ∨ D i) : ¬above S p i := by
  have t := (d.frame.h i).mpr q
  intro l
  exact t.2 (by rw [p0.2 i t.1 l]; exact p0.1.1)

omit w in
theorem spareKey (d : Deck S U W C D X M N f) (p0 : Spare S U p)
    (s : Solo S X C N a) : M p ∨ p=a := by
  have c : ignores S C p := fun _ t => untouched d p0 (.inr (.inl t))
  have v : ignores S D p := fun _ t => untouched d p0 (.inr (.inr t))
  have b : ignores S W p := fun _ t => untouched d p0 (.inl t)
  by_cases x : X p
  · exact .inr (s.2.2 p x (by rw [c.eq]; exact d.first))
  rcases d.exhaust p p0.1 b.n x with l|l|l
  · obtain ⟨i,_,t⟩ := Fan.nonempty (U:=C) (N:=N) (by have := d.first; omega)
    exact False.elim (c i t (l _ t))
  · obtain ⟨i,_,t⟩ := Fan.nonempty (U:=D) (N:=N) (by have := d.other; omega)
    exact False.elim (v i t (l _ t))
  exact .inl l

theorem free (u : Plan R d h P Y)
    (j : Deck S (apery S m) W C D X M (endAt m d h) f)
    (r : Solo S X C (endAt m d h) a) :
    ∃ i, M i ∧ Spare S (apery S m) i := by
  obtain ⟨p,q⟩ := w.pair u
  rcases spareKey j p r with b|b
  · exact ⟨_,b,p⟩
  rcases spareKey j q r with c|c
  · exact ⟨_,c,q⟩
  omega
end Base
end Chomp.Band
