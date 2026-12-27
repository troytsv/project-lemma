module

public import Proof.Splice

@[expose] public section

namespace Thin

theorem Ends.reverse {V : Type} {x y u v : V} (p : Ends x y u v) : Ends x y v u := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

theorem Ends.swap {V : Type} {x y u v : V} (p : Ends x y u v) : Ends y x u v := p.symm

namespace Trace

variable {V : Type} {A B C : Trace V} {c : Bool} {u v x y : V} {t : Nat}

def Bond (A : Trace V) (c : Bool) (x y : V) := A.Step x y ∨ (c = true ∧ Ends A.first A.last x y)

theorem Bond.symm (e : A.Bond c x y) : A.Bond c y x :=
  e.imp (fun h => h.symm) (fun h => ⟨h.1,h.2.reverse⟩)

theorem bond_true : A.Bond true x y ↔ A.Edge x y := by
  constructor
  · rintro (h | ⟨_,e⟩)
    · exact h.edge
    exact e.use (fun _ _ t => t.symm) A.close
  intro e
  exact e.split.imp id (fun h => ⟨rfl,h⟩)

theorem bond_false : A.Bond false x y ↔ A.Step x y := by simp [Bond]

def after (A : Trace V) (t : Nat) := if t+1 < A.n then A.f (t+1) else A.first
def Slot (A : Trace V) (c : Bool) (t : Nat) := t < A.n ∧ (t+1 < A.n ∨ c=true)

theorem Bond.slot (e : A.Bond c x y) :
    ∃ t, A.Slot c t ∧ Ends x y (A.f t) (A.after t) := by
  rcases e with ⟨i,j,hi,hj,d,rfl,rfl⟩|⟨h,g⟩
  · rcases d with d | d
    · subst j
      exact ⟨i,⟨hi,.inl hj⟩,.inl ⟨rfl,ite_eq_left hj⟩⟩
    subst i
    exact ⟨j,⟨hj,.inl hi⟩,.inr ⟨rfl,ite_eq_left hi⟩⟩
  have := A.pos
  refine ⟨A.n-1,⟨by omega,.inr h⟩,?_⟩
  rw [after,ite_eq_right (by omega)]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

def extendIdx (t q i : Nat) := if i ≤ t then i else i+q

/-- Interpose the entire listing B after one position of A. The position
    can be the final one of a cycle. -/
def put (A B : Trace V) (t : Nat) (ht : t < A.n) (d : A.Apart B) : Trace V where
  n := A.n+B.n
  f i := if i ≤ t then A.f i else if i ≤ t+B.n then B.f (i-t-1) else A.f (i-B.n)
  pos := by omega
  unique := by
    intro i j hi hj e
    split at e
    · split at e
      · exact A.unique (by omega) (by omega) e
      split at e
      · exact False.elim (d ⟨_,by omega,e⟩ ⟨_,by omega,rfl⟩)
      have := A.unique (by omega) (by omega) e
      omega
    split at e
    · split at e
      · exact False.elim (d ⟨_,by omega,rfl⟩ ⟨_,by omega,e⟩)
      split at e
      · have := B.unique (by omega) (by omega) e
        omega
      exact False.elim (d ⟨_,by omega,rfl⟩ ⟨_,by omega,e⟩)
    split at e
    · have := A.unique (by omega) (by omega) e
      omega
    split at e
    · exact False.elim (d ⟨_,by omega,e⟩ ⟨_,by omega,rfl⟩)
    have := A.unique (by omega) (by omega) e
    omega

variable (ht : t < A.n) (d : A.Apart B)

theorem old_at (i : Nat) : (A.put B t ht d).f (extendIdx t B.n i) = A.f i := by
  dsimp only [put,extendIdx]
  split
  · rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]

theorem new_at (i : Nat) (hi : i < B.n) : (A.put B t ht d).f (t+1+i) = B.f i := by
  dsimp only [put]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show t+1+i-t-1=i by omega]

theorem put_first : (A.put B t ht d).first = A.first := by
  simp only [first,put,ite_eq_left (Nat.zero_le t)]

theorem put_last : (A.put B t ht d).last = if t+1<A.n then A.last else B.last := by
  have := B.pos
  dsimp only [last,put]
  rw [ite_eq_right (by omega)]
  split
  · rw [ite_eq_right (by omega),show A.n+B.n-1-t-1=B.n-1 by omega]
  rw [ite_eq_left (by omega),show A.n+B.n-1-B.n=A.n-1 by omega]

theorem put_mem : (A.put B t ht d).Has u ↔ A.Has u ∨ B.Has u := by
  constructor
  · rintro ⟨i,hi,f⟩
    change i < A.n+B.n at hi
    dsimp only [put] at f
    split at f
    · exact .inl ⟨i,by omega,f⟩
    split at f
    · exact .inr ⟨i-t-1,by omega,f⟩
    exact .inl ⟨i-B.n,by omega,f⟩
  rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact ⟨extendIdx t B.n i,show _<A.n+B.n by unfold extendIdx; split <;> omega,old_at ht d i⟩
  exact ⟨t+1+i,show _<A.n+B.n by omega,new_at ht d i hi⟩

theorem put_middle (e : B.Step u v) : (A.put B t ht d).Step u v := by
  obtain ⟨i,j,hi,hj,q,rfl,rfl⟩ := e
  refine ⟨t+1+i,t+1+j,show _<A.n+B.n by omega,show _<A.n+B.n by omega,?_,
    new_at ht d i hi,new_at ht d j hj⟩
  unfold Beside at *
  omega

theorem put_keep (e : A.Bond c u v) (ne : ¬ Ends (A.f t) (A.after t) u v) :
    (A.put B t ht d).Bond c u v := by
  rcases e with ⟨i,j,hi,hj,q,rfl,rfl⟩ | ⟨z,p⟩
  · have h1 : ¬ (i=t ∧ t+1=j) := by
      rintro ⟨rfl,rfl⟩
      exact ne (.inl ⟨rfl,(ite_eq_left hj).symm⟩)
    have h2 : ¬ (j=t ∧ t+1=i) := by
      rintro ⟨rfl,rfl⟩
      exact ne (.inr ⟨(ite_eq_left hi).symm,rfl⟩)
    refine .inl ⟨extendIdx t B.n i,extendIdx t B.n j,
      show _<A.n+B.n by unfold extendIdx; split <;> omega,
      show _<A.n+B.n by unfold extendIdx; split <;> omega,?_,old_at ht d i,old_at ht d j⟩
    unfold Beside at *
    unfold extendIdx
    split <;> split <;> omega
  right
  have h : t+1 < A.n := by
    apply Decidable.byContradiction
    intro g
    apply ne
    rw [after,ite_eq_right g]
    have e : A.f t=A.last := congrArg A.f (show t=A.n-1 by omega)
    rw [e]
    exact p.swap
  rw [put_first,put_last,ite_eq_left h]
  exact ⟨z,p⟩

end Trace
end Thin
