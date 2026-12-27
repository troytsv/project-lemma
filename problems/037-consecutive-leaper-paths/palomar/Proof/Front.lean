module

public import Proof.Connect
public import Proof.Graft

@[expose] public section

namespace Thin

/-- A physical cycle of one family, visiting all of that family's middle
    squares. No size, parity of width, layer or second contact is supplied. -/
structure Front (r n a : Nat) (P : Trace Point) : Prop where
  loop : Loop r n P
  same : ∀ ⦃z⦄, P.Has z → family r z=a
  full : ∀ z, OnBoard r n z → Band r z → family r z=a → P.Has z
  access : ∃ x y, Boundary r a x y ∧ P.Edge x y

variable {r n a b : Nat} {P Q : Trace Point}

theorem Front.apart (F : Front r n a P) (G : Front r n b Q) (ne : a≠b) : P.Apart Q :=
  fun _ h g => ne ((F.same h).symm.trans (G.same g))

theorem family_shift (r : Nat) (x : Point) : family r (shift (4*r+2) x) = family r x := by
  by_cases H : r≤x.1 ∧ x.1≤2*r <;> simp [family,shift,H] <;> omega

theorem Front.add (F : Front r n a P) (hr : 3≤r) (ha : a<2) :
    ∃ C, Front r (n+(4*r+2)) a C ∧ C.n=P.n+(r+1)*(4*r+2) := by
  obtain ⟨x,y,p,e⟩ := F.access
  obtain ⟨k,hk,rfl,rfl⟩ := identify (F.loop.2 e) p (F.loop.1 e.right)
  obtain ⟨B,D⟩ := panel hr ha hk
  have valid : P.Valid true (Jump r) := fun _ _ edge => F.loop.2 (Trace.bond_true.mp edge)
  obtain ⟨C,L,K⟩ := panel_add hr D (shift_valid valid) (moved_apart D)
    (shift_bond (Trace.bond_true.mpr e))
  refine ⟨C,⟨⟨?_,fun _ _ edge => L.valid (Trace.bond_true.mpr edge)⟩,?_,?_,⟨_,_,p,K.edge⟩⟩,?_⟩
  · intro z h
    rcases (L.mem z).mp h with v|v
    · obtain ⟨u,g,rfl⟩ := Trace.map_has.mp v
      have s := F.loop.1 g
      exact ⟨s.1,Nat.add_lt_add_right s.2 _⟩
    have s := D.inside v
    exact ⟨s.1,Nat.lt_of_lt_of_le s.2 (Nat.le_add_left _ _)⟩
  · intro z h
    rcases (L.mem z).mp h with v|v
    · obtain ⟨u,g,rfl⟩ := Trace.map_has.mp v
      exact (family_shift r u).trans (F.same g)
    exact D.same v
  · intro z h m v
    rw [L.mem]
    by_cases i : z.2<4*r+2
    · exact .inr (D.full _ ⟨h.1,i⟩ m v)
    let u : Point := (z.1,z.2-(4*r+2))
    have e' : shift (4*r+2) u=z := Prod.ext rfl (Nat.sub_add_cancel (by omega))
    have hd : OnBoard r n u := ⟨h.1,by have := h.2; dsimp [u]; omega⟩
    have c : family r u=a := by rw [← family_shift r u,e',v]
    exact .inl (Trace.map_has.mpr ⟨u,F.full _ hd m c,e'⟩)
  rw [L.size,D.size]
  rfl

/-- Single-family extension is separate from insertion on a single list
    that has one contact of each family. -/
theorem Front.grow (F : Front r n a P) (hr : 3≤r) (ha : a<2) (q : Nat) :
    ∃ C, Front r (n+(4*r+2)*q) a C ∧ C.n=P.n+(r+1)*((4*r+2)*q) := by
  induction q with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using
      (show ∃ C, Front r n a C ∧ C.n=P.n from ⟨P,F,rfl⟩)
  | succ q ih =>
    obtain ⟨B,D,e⟩ := ih
    obtain ⟨C,G,g⟩ := D.add hr ha
    rw [Nat.mul_succ (4*r+2),← Nat.add_assoc,Nat.mul_add (r+1),← Nat.add_assoc P.n]
    exact ⟨C,G,by rw [g,e]⟩

end Thin
