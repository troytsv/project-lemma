module

public import Lemma034.OffsetBase

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

namespace Base
variable (w : Base S R m d h)
include w

theorem lower (s : safe S x) : ∃ a, R a ∧ x=m+a :=
  (w.pieces s.1).resolve_left s.2

theorem atom (v : R p) (e : p<m) : Atom S (m+p) := by
  have := w.two
  refine ⟨⟨(w.atOffset _).mpr v,by omega⟩,?_⟩
  intro a b u v h
  rcases w.pieces u with a0 | ⟨i,_,ai⟩
  · exact .inl a0
  rcases w.pieces v with b0 | ⟨j,_,bj⟩
  · exact .inr b0
  omega

theorem cut : trigger S m (endAt m d h) x ↔ ∃ p, first R h p ∧ x=m+p := by
  have := w.pad
  have := w.lt
  have := w.me
  constructor
  · rintro ⟨a,y,_,c⟩
    obtain ⟨p,z,hp⟩ := w.lower a.1
    have := w.clears.mp c
    exact ⟨p,⟨z,by omega,by omega⟩,hp⟩
  rintro ⟨p,⟨z,p0,p1⟩,rfl⟩
  have := w.thin p (by omega) z
  exact ⟨w.atom z (by omega),by omega,by omega,w.clears.mpr (by omega)⟩

theorem high : High S S i ↔ ∃ p q, R p ∧ R q ∧ i=2*m+(p+q) := by
  have := w.two
  constructor
  · intro a
    apply Classical.byContradiction
    intro bad
    refine a.2 ⟨a.1,?_⟩
    intro u v x y e
    by_cases hu : u=0
    · exact .inl hu
    by_cases hv : v=0
    · exact .inr hv
    obtain ⟨p,b,l⟩ := w.lower ⟨x,hu⟩
    obtain ⟨q,c,t⟩ := w.lower ⟨y,hv⟩
    exact False.elim (bad ⟨p,q,b,c,by omega⟩)
  rintro ⟨p,q,x,y,e⟩
  have u := (w.atOffset _).mpr x
  have v := (w.atOffset _).mpr y
  have z : i=m+p+(m+q) := by omega
  exact ⟨⟨by rw [z]; exact w.numerical.add u v,by omega⟩,fun a => by
    have := a.2 _ _ u v z
    omega⟩

theorem root : above S m (2*m+i) ↔ R i := by
  rw [← w.atOffset i]
  exact ⟨fun ⟨j,p,t⟩ => (show j=m+i by omega) ▸ p,fun a => ⟨m+i,a,by omega⟩⟩

theorem spills : spill S m S i ↔ ∃ e, R e ∧ i=2*m+e := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨p,q,_,_,rfl⟩ := w.high.mp u
    exact ⟨_,w.root.mp v,rfl⟩
  rintro ⟨e,a,rfl⟩
  exact ⟨w.high.mpr ⟨e,0,a,w.zero,rfl⟩,w.root.mpr a⟩

theorem tops : special S m S i ↔ ∃ e, target R e ∧ i=2*m+e := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨p,q,b,c,rfl⟩ := w.high.mp u
    exact ⟨_,⟨⟨p,q,b,c,rfl⟩,fun j => v (w.root.mpr j)⟩,rfl⟩
  rintro ⟨e,⟨⟨p,q,b,c,rfl⟩,n⟩,rfl⟩
  exact ⟨w.high.mpr ⟨p,q,b,c,rfl⟩,fun v => n (w.root.mp v)⟩

theorem remainder : High S (apery S m) i ↔ ∃ e, target R e ∧ i=2*m+e := by
  rw [← w.tops]
  exact high_after _ _ _ _

theorem compare (e : m+p ≠ 2*m+i) : above S (m+p) (2*m+i) ↔ link R p i := by
  constructor
  · rintro ⟨x,y,t⟩
    obtain ⟨q,v,b⟩ := w.lower ⟨y,by omega⟩
    exact ⟨q,v,by omega⟩
  rintro ⟨q,v,b⟩
  exact ⟨_,(w.atOffset q).mpr v,by omega⟩

theorem compareLow (a : p<m) : above S (m+p) (2*m+i) ↔ link R p i :=
  w.compare (by omega)

end Base
end Chomp.Band
