module

public import Proof.Interpose

@[expose] public section

namespace Thin.Trace

variable {V : Type} {A B C D : Trace V} {c : Bool} {u v x y : V} {t : Nat}
  {R : V → V → Prop}

def Valid (A : Trace V) (c : Bool) (R : V → V → Prop) : Prop :=
  ∀ ⦃x y⦄, A.Bond c x y → R x y

theorem put_valid (slot : A.Slot c t) (d : A.Apart B) (sym : ∀ ⦃u v⦄, R u v → R v u)
    (old : A.Valid c R) (new : ∀ ⦃x y⦄, B.Step x y → R x y)
    (l : R (A.f t) B.first) (r : R B.last (A.after t)) :
    (A.put B t slot.1 d).Valid c R := by
  let P := A.put B t slot.1 d
  have ht := slot.1
  have nb := B.pos
  have next (i : Nat) (hi : i+1<A.n+B.n) : R (P.f i) (P.f (i+1)) := by
    by_cases before : i<t
    · dsimp only [P,put]
      rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      exact old (.inl ⟨i,i+1,by omega,by omega,.inl rfl,rfl,rfl⟩)
    by_cases start : i=t
    · subst i
      dsimp only [P,put]
      rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        show t+1-t-1=0 by omega]
      exact l
    by_cases mid : i<t+B.n
    · dsimp only [P,put]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega)]
      exact new ⟨i-t-1,i+1-t-1,by omega,by omega,.inl (by omega),rfl,rfl⟩
    by_cases last : i=t+B.n
    · have h : t+1<A.n := by omega
      rw [after,ite_eq_left h] at r
      dsimp only [P,put]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),
        show i-t-1=B.n-1 by omega,show i+1-B.n=t+1 by omega]
      exact r
    dsimp only [P,put]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
    exact old (.inl ⟨i-B.n,i+1-B.n,by omega,by omega,.inl (by omega),rfl,rfl⟩)
  intro x y e
  rcases e with ⟨i,j,hi,hj,h,rfl,rfl⟩|⟨z,g⟩
  · rcases h with d | d
    · subst j
      exact next i hj
    subst i
    exact sym (next j hi)
  rw [put_first,put_last] at g
  split at g
  · exact old (.inr ⟨z,g⟩)
  rw [after,ite_eq_right (by assumption)] at r
  exact g.use sym (sym r)

/-- Old positions occur in order, with the starting index and, for an
    open path, the final index preserved. The vertices can be relabelled. -/
def Embeds (A C : Trace V) (c : Bool) (f : V → V) :=
  ∃ j : Nat → Nat, (∀ i t, i < t → j i < j t) ∧ j 0 = 0 ∧
    (c=false → j (A.n-1) = C.n-1) ∧ ∀ i, i < A.n → j i < C.n ∧ C.f (j i) = f (A.f i)

theorem Embeds.trans {f g : V → V} (a : A.Embeds B c f) (b : B.Embeds C c g) :
    A.Embeds C c (fun x => g (f x)) := by
  obtain ⟨i,u,p,q,w⟩ := a
  obtain ⟨j,v,z,s,t⟩ := b
  refine ⟨fun k => j (i k),fun _ _ e => v _ _ (u _ _ e),(congrArg j p).trans z,
    fun h => (congrArg j (q h)).trans (s h),?_⟩
  intro k hk
  obtain ⟨i',e⟩ := w k hk
  obtain ⟨j',y⟩ := t _ i'
  exact ⟨j',y.trans (congrArg g e)⟩

theorem put_embeds (slot : A.Slot c t) (d : A.Apart B) :
    A.Embeds (A.put B t slot.1 d) c id := by
  have ht := slot.1
  refine ⟨extendIdx t B.n,?_,?_,?_,?_⟩
  · intro i j h
    unfold extendIdx
    split <;> split <;> omega
  · simp [extendIdx]
  · intro z
    have h := slot.2.resolve_right (by simp [z])
    change extendIdx t B.n (A.n-1) = A.n+B.n-1
    unfold extendIdx
    split <;> omega
  intro i hi
  exact ⟨show extendIdx t B.n i < A.n+B.n by unfold extendIdx; split <;> omega,old_at ht d i⟩

structure Added (c : Bool) (R : V → V → Prop) (A B C : Trace V) (u v x y : V) : Prop where
  size : C.n = A.n+B.n
  mem : ∀ z, C.Has z ↔ A.Has z ∨ B.Has z
  order : A.Embeds C c id
  valid : C.Valid c R
  kept : ∀ {z w}, A.Bond c z w → ¬ Ends u v z w → C.Bond c z w
  inner : ∀ {z w}, B.Edge z w → ¬ Ends x y z w → C.Step z w

theorem attach_at (slot : A.Slot c t) (sym : ∀ ⦃u v⦄, R u v → R v u)
    (ok : A.Valid c R) (round : ∀ ⦃z w⦄, B.Edge z w → R z w)
    (apart : A.Apart B) (e : B.Edge x y)
    (l : R (A.f t) x) (r : R (A.after t) y) :
    ∃ C, Added c R A B C (A.f t) (A.after t) x y := by
  obtain ⟨D,n,dx,dy,m,k⟩ := cut e
  have d : A.Apart D := fun z h g => apart h ((m z).1 g)
  have v : ∀ ⦃z w⦄, D.Step z w → R z w :=
    fun z w q => round ((k z w).1 q.edge)
  rw [← dx] at l
  rw [← dy] at r
  refine ⟨A.put D t slot.1 d,⟨congrArg (A.n+·) n,?_,put_embeds slot d,
    put_valid slot d sym ok v l (sym r),fun {_ _} g q => put_keep slot.1 d g q,?_⟩⟩
  · intro z
    rw [put_mem,m]
  intro z w h a
  apply put_middle
  rcases ((k z w).2 h).split with p | p
  · exact p
  rw [dx,dy] at p
  exact False.elim (a p)

theorem attach (sym : ∀ ⦃u v⦄, R u v → R v u)
    (ok : A.Valid c R) (round : ∀ ⦃z w⦄, B.Edge z w → R z w)
    (apart : A.Apart B) (old : A.Bond c u v) (edge : B.Edge x y)
    (l : R u x) (r : R v y) : ∃ C, Added c R A B C u v x y := by
  obtain ⟨t,s,h⟩ := old.slot
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact attach_at s sym ok round apart edge l r
  obtain ⟨C,S⟩ := attach_at s sym ok round apart edge.symm r l
  exact ⟨C,S.size,S.mem,S.order,S.valid,fun {_ _} a b => S.kept a (fun e => b e.swap),
    fun {_ _} a b => S.inner a (fun e => b e.swap)⟩

end Thin.Trace
