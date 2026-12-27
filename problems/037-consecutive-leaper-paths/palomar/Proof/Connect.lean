module

public import Proof.Coordinates

@[expose] public section

namespace Thin

theorem Trace.Has.neighbor {V : Type} {A : Trace V} {x : V} (e : A.Has x) :
    ∃ y, A.Edge x y := by
  obtain ⟨i,hi,rfl⟩ := e
  by_cases h : i+1 < A.n
  · exact ⟨_,i,i+1,hi,h,.inl (.inl rfl),rfl,rfl⟩
  exact ⟨_,i,0,hi,A.pos,.inr (.inr ⟨rfl,by omega⟩),rfl,rfl⟩

variable {r n a b : Nat} {P Q : Trace Point} {x y : Point}

def Trail (r n : Nat) (A : Trace Point) : Prop :=
  (∀ ⦃x⦄, A.Has x → OnBoard r n x) ∧ ∀ ⦃x y⦄, A.Step x y → Jump r x y

def Loop (r n : Nat) (A : Trace Point) : Prop :=
  (∀ ⦃x⦄, A.Has x → OnBoard r n x) ∧ ∀ ⦃x y⦄, A.Edge x y → Jump r x y

theorem FamilyCycle.apart (F : FamilyCycle r n a P) (G : FamilyCycle r n b Q)
    (ne : a ≠ b) : P.Apart Q := by
  intro z h g
  exact ne ((F.same h).symm.trans (G.same g))

/-- A prescribed jump between two disjoint cycles, even when the two
    sizes differ. The indices are the last and first points of the pieces. -/
theorem bridge (F : Loop r n P) (G : Loop r n Q) (dis : P.Apart Q)
    (left : P.Has x) (right : Q.Has y) (jump : Jump r x y) :
    ∃ T, Trail r n T ∧ T.n = P.n + Q.n ∧ T.f (P.n-1) = x ∧ T.f P.n = y := by
  obtain ⟨_,e⟩ := left.neighbor
  obtain ⟨_,f⟩ := right.neighbor
  obtain ⟨A,na,_,la,ma,ea⟩ := Trace.cut e.symm
  obtain ⟨B,nb,fb,_,mb,eb⟩ := Trace.cut f
  have d : A.Apart B := fun z i j => dis ((ma z).1 i) ((mb z).1 j)
  refine ⟨A.cat B d,⟨?_,?_⟩,?_,?_,?_⟩
  · intro z h
    rw [Trace.cat_has,ma,mb] at h
    exact h.elim (fun t => F.1 t) (fun t => G.1 t)
  · intro z w h
    rw [Trace.cat_step,la,fb] at h
    rcases h with t | t | t
    · exact F.2 ((ea z w).1 t.edge)
    · exact G.2 ((eb z w).1 t.edge)
    exact t.use jump_symm jump
  · change A.n+B.n = _
    rw [na,nb]
  · rw [← na]
    dsimp only [Trace.cat]
    rw [ite_eq_left (by have := A.pos; omega)]
    exact la
  rw [← na]
  dsimp only [Trace.cat]
  rw [ite_eq_right (by omega),Nat.sub_self]
  exact fb

/-- The given oriented jump will occur between the two halves. -/
theorem open_join (F : FamilyCycle r n a P) (G : FamilyCycle r n b Q)
    (ne : a ≠ b) (left : P.Has x) (right : Q.Has y) (jump : Jump r x y) :
    ∃ T, Trail r n T ∧ T.n = 2*(r+1)*n ∧ T.f ((r+1)*n-1) = x ∧ T.f ((r+1)*n) = y := by
  have a := bridge (P:=P) (Q:=Q) (r:=r) (n:=n) ⟨F.inside,F.jump⟩ ⟨G.inside,G.jump⟩
    (F.apart G ne) left right jump
  rw [F.size,G.size,← Nat.two_mul,← Nat.mul_assoc] at a
  exact a

theorem closed_join (F : FamilyCycle r n 0 P) (G : FamilyCycle r n 1 Q) :
    ∃ T, Loop r n T ∧ T.n+2 = 2*(r+1)*n := by
  obtain ⟨u,up⟩ := F.upper rfl
  obtain ⟨v,dn⟩ := G.lower rfl
  obtain ⟨A,na,fa,la,ma,ea⟩ := Trace.peel up.1 up.2.1 up.2.2
  obtain ⟨B,nb,fb,lb,mb,eb⟩ := Trace.peel dn.2.1 dn.1 (Ne.symm dn.2.2)
  have d : A.Apart B := fun z i j => F.apart G (by decide) ((ma z).1 i).1 ((mb z).1 j).1
  have e : Jump r (r,0) (2*r,r+1) := by simp only [Jump, Direct]; omega
  have f : Jump r (r,2*r) (2*r,3*r+1) := by simp only [Jump, Direct]; omega
  refine ⟨A.cat B d,⟨?_,?_⟩,?_⟩
  · intro z h
    rw [Trace.cat_has,ma,mb] at h
    exact h.elim (fun t => F.inside t.1) (fun t => G.inside t.1)
  · intro z w h
    rw [Trace.cat_edge,fa,la,fb,lb] at h
    rcases h with t | t | t | t
    · exact F.jump ((ea z w).1 t).1
    · exact G.jump ((eb z w).1 t).1
    · exact t.use jump_symm f
    exact t.use jump_symm e
  change A.n+B.n+2 = _
  rw [F.size] at na
  rw [G.size] at nb
  rw [Nat.mul_assoc,Nat.two_mul]
  omega

theorem repeat_wide (r q : Nat) (hq : 0 < q) : 4*r+2 ≤ (4*r+2)*q := by
  have u := Nat.mul_le_mul_left (4*r+2) hq
  rwa [Nat.mul_one] at u

theorem forced_join (hr : 3 ≤ r) (q : Nat) (hq : 0 < q) (nq : n=(4*r+2)*q)
    (inA : OnBoard r n x) (inB : OnBoard r n y) (mx : Band r x) (my : Band r y)
    (j : Jump r x y) :
    ∃ T, Trail r n T ∧ T.n = 2*(r+1)*n ∧ T.f ((r+1)*n-1) = x ∧ T.f ((r+1)*n) = y := by
  subst n
  obtain ⟨P,F⟩ := families hr (family_lt r x) q hq
  obtain ⟨Q,G⟩ := families hr (family_lt r y) q hq
  exact open_join F G (family_ne mx my j) (F.full x inA mx rfl) (G.full y inB my rfl) j

theorem two_tours (hr : 3 ≤ r) (q : Nat) (hq : 0 < q) (nq : n=(4*r+2)*q) :
    (∃ T, Trail r n T ∧ T.n = 2*(r+1)*n) ∧ (∃ T, Loop r n T ∧ T.n + 2 = 2*(r+1)*n) := by
  subst n
  obtain ⟨P,F⟩ := families hr (a:=0) (by decide) q hq
  obtain ⟨Q,G⟩ := families hr (a:=1) (by decide) q hq
  obtain ⟨u,p⟩ := F.upper rfl
  obtain ⟨v,s⟩ := G.lower rfl
  have j : Jump r (r,0) (2*r,r+1) := by simp only [Jump,Direct]; omega
  obtain ⟨T,h,e,_⟩ := open_join F G (by decide) p.1.left s.1.left j
  exact ⟨⟨T,h,e⟩,closed_join F G⟩

end Thin
