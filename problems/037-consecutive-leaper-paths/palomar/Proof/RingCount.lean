module

public import Proof.Sockets

@[expose] public section

namespace Thin.Crown
open ThinWrap

noncomputable def yes (P : Prop) : Int := by
  classical
  exact if P then 1 else 0

theorem yes_on {P : Prop} (u : P) : yes P=1 := by simp [yes,u]
theorem yes_off {P : Prop} (u : ¬P) : yes P=0 := by simp [yes,u]
theorem yes_bit (P : Prop) : 0≤yes P ∧ yes P≤1 := by unfold yes;split <;> omega

noncomputable def count (A : Corner → Prop) :=
  yes (A (false,false))+yes (A (false,true))+yes (A (true,false))+yes (A (true,true))

theorem comparison {A B : Corner → Prop} (sub : ∀ c, B c → A c) :
    count B≤count A ∧ (count A≤count B → ∀ c, A c → B c) := by
  have m (c : Corner) : yes (B c)≤yes (A c) := by
    by_cases b : B c
    · rw [yes_on b,yes_on (sub c b)];omega
    rw [yes_off b];exact (yes_bit _).1
  have f (c : Corner) (p : yes (A c)≤yes (B c)) (z : A c) : B c := by
    apply Classical.byContradiction
    intro no
    rw [yes_on z,yes_off no] at p;omega
  have b := m (false,false)
  have d := m (false,true)
  have e := m (true,false)
  have g := m (true,true)
  unfold count
  refine ⟨by omega,?_⟩
  rintro s ⟨a,c⟩
  cases a <;> cases c <;> apply f <;> omega

theorem count_positive {A : Corner → Prop} {c : Corner} (v : A c) :
    1≤count A := by
  have := yes_bit (A (false,false))
  have := yes_bit (A (false,true))
  have := yes_bit (A (true,false))
  have := yes_bit (A (true,true))
  unfold count
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> have := yes_on v <;> omega

namespace Layer
variable {h : Int} {A : Corner → Prop} {E : Graph} (L : Layer h A E) (g : 3≤h)
include L

theorem available (pos : 1≤h) : 1≤count A := by
  by_cases e : ∃ c, A c
  · obtain ⟨_,u⟩ := e;exact count_positive u
  apply False.elim
  apply L.exit (box h) ⟨(0,1),by simp only [box];omega⟩
  intro p b
  have z : ¬End h A p := by rintro ⟨c,_,t,_⟩;exact e ⟨c,t⟩
  obtain ⟨x,y,n,l,w⟩ := L.full b z
  exact ⟨x,y,n,l,w,(L.step (L.rev l)).1,(L.step (L.rev w)).1⟩

include g
theorem expense : count (pass h E) < count A := by
  have m := comparison (A:=A) (B:=pass h E) (fun _ e => (L.corner g (s:=false) e).1)
  apply Int.lt_of_not_ge
  intro no
  have blocked : ∀ p q, ¬End h A p → E p q → ¬End h A q := by
    rintro p q open' u ⟨c,s,a,rfl⟩
    have k := (L.corner g ((L.route g c s).mpr (m.2 no c a))).2
    have forced := forbid (L.edge g c s a) (L.rev u) k
    exact open' ⟨c,!s,a,forced.trans (at_swap h c s 0 1).symm⟩
  apply L.exit (fun p => box h p ∧ ¬End h A p) ⟨(2,3),by
    have d : deep h (2,3) := by simp only [deep];omega
    exact ⟨deep_box d,deep_free d⟩⟩
  rintro p ⟨b,u⟩
  obtain ⟨x,y,n,l,w⟩ := L.full b u
  exact ⟨x,y,n,l,w,⟨(L.step (L.rev l)).1,blocked _ _ u l⟩,
    ⟨(L.step (L.rev w)).1,blocked _ _ u w⟩⟩

theorem peel : Layer (h-2) (pass h E) (next h E) := by
  refine ⟨L.shrink,?_,?_⟩
  · intro p b w
    have v := in_box.mp b
    refine inner_pair b (L.full (deep_box v) (deep_free v)) ?_
    intro y t
    apply Classical.byContradiction
    intro n
    obtain ⟨c,s,j,u,_⟩ := L.send g v n t
    exact w ⟨c,s,j,inset_inj (by rw [u,at_next];rfl)⟩
  intro tall c s a
  have b : box (h-2) (atC (h-2) c s 0 1) := at_box.mpr (by omega)
  have v := in_box.mp b
  apply L.inner_end b (L.full (deep_box v) (deep_free v)) (q:=atC h c s 1 2)
  · rw [at_next]; exact L.rev ((L.route g c s).mpr a)
  · rw [at_deep];omega
  intro y t n
  obtain ⟨d,j,_,u,w⟩ := L.send g v n t
  have eq : atC (h-2) c s 0 1=atC (h-2) d j 0 1 := inset_inj (by rw [u,at_next];rfl)
  obtain ⟨rfl,rfl⟩ := at_unique (by omega) eq
  exact w

omit L g in
theorem price (n : Nat) {h : Int} {A : Corner → Prop} {E : Graph}
    (t : Layer h A E) (pos : 1≤h) (small : h≤n) : h≤2*count A := by
  induction n generalizing h A E with
  | zero => omega
  | succ n ih =>
    by_cases f : 3≤h
    · have d := t.expense f
      have q := ih (t.peel f) (by omega) (by omega)
      omega
    have := t.available pos
    omega

omit g in
theorem cost (z : 1≤h) : h≤2*count A := L.price h.toNat z (by omega)

end Layer
end Thin.Crown
