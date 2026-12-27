module

public import Proof.RingCount

@[expose] public section

namespace Thin.Crown
open ThinWrap

/-- Opposite kinds of vertex need not use disjoint clocks. Only like
kinds are compared when one of the two neighbours is identified. -/
def chain (h : Int) (t : V → Int) (x y : V) : Prop :=
  box h x ∧ box h y ∧ diag x y ∧ 0<t x ∧ 0<t y ∧ (t x+1=t y ∨ t y+1=t x)

variable {h : Int} {t : V → Int} {u v w : V} {E : Graph}

theorem closed_descent (t : V → Int) (P : V → Prop) (pos : ∀ p, P p → 0<t p)
    (go : ∀ p, P p → ∃ y, P y ∧ t y < t p) (start : ∃ p, P p) : False := by
  have never (n : Nat) : ∀ p, P p → t p ≤ n → False := by
    induction n with
    | zero => intro p a _;have := pos p a;omega
    | succ n ih =>
      intro p a b
      obtain ⟨q,s,w⟩ := go p a
      exact ih q s (by omega)
  obtain ⟨x,v⟩ := start
  exact never (t x).toNat x v (by omega)

theorem chain_forest (h : Int) (t : V → Int)
    (unique : ∀ ⦃x y⦄, box h x → box h y → x.1%2=y.1%2 → 0<t x → t x=t y → x=y) :
    Forest h (chain h t) := by
  have fromMark (p x y : V) (a : chain h t p x) (b : chain h t p y) :
      t x=t y → x=y := by
    have d := a.2.2.1.1
    have e := b.2.2.1.1
    exact unique a.2.1 b.2.1 (by omega) a.2.2.2.2.1
  refine ⟨?_,fun _ _ a => ⟨a.1,a.2.2.1⟩,?_,?_⟩
  · rintro p q ⟨a,b,d,z,v,e⟩
    exact ⟨b,a,d.flip,v,z,e.symm⟩
  · intro p q x y a b n e
    have k : t x≠t y := fun l => n (fromMark p x y a b l)
    have := a.2.2.2.2.2
    have := b.2.2.2.2.2
    have := e.2.2.2.2.2
    exact (show t q=t x ∨ t q=t y by omega).imp (fromMark p q x e a) (fromMark p q y e b)
  intro P start go
  apply closed_descent t P _ _ start
  · intro p a
    obtain ⟨_,_,_,e,_⟩ := go p a
    exact e.2.2.2.1
  intro p a
  obtain ⟨x,y,n,b,d,u,v⟩ := go p a
  have k : t x≠t y := fun l => n (fromMark p x y b d l)
  have := b.2.2.2.2.2
  have := d.2.2.2.2.2
  by_cases w : t x<t p
  · exact ⟨x,u,w⟩
  exact ⟨y,v,by omega⟩

theorem Forest.peel (L : Forest h E) (_g : 3≤h) (A : Corner → Prop)
    (full : ∀ p, deep h p → Double E p)
    (entered : ∀ c s, A c → used h E c s)
    (out : ∀ p q, deep h p → ¬deep h q → E p q →
      ∃ c s, A c ∧ p=atC h c s 2 3 ∧ q=atC h c s 1 2) :
    Layer (h-2) A (next h E) := by
  refine ⟨L.shrink,?_,?_⟩
  · intro p b w
    have v := in_box.mp b
    refine inner_pair b (full _ v) ?_
    intro y t
    apply Classical.byContradiction
    intro n
    obtain ⟨c,s,j,u,_⟩ := out _ _ v n t
    exact w ⟨c,s,j,inset_inj (by rw [u,at_next];rfl)⟩
  intro tall c s a
  have b : box (h-2) (atC (h-2) c s 0 1) := at_box.mpr (by omega)
  have v := in_box.mp b
  apply L.inner_end b (full _ v) (q:=atC h c s 1 2)
  · rw [at_next]; exact L.rev (entered c s a)
  · rw [at_deep];omega
  intro y t n
  obtain ⟨d,j,_,u,w⟩ := out _ _ v n t
  have eq : atC (h-2) c s 0 1=atC (h-2) d j 0 1 := inset_inj (by rw [u,at_next];rfl)
  obtain ⟨rfl,rfl⟩ := at_unique (by omega) eq
  exact w

end Thin.Crown
