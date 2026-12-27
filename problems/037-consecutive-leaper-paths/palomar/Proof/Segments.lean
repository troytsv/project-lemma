module

public import Proof.Circuit

@[expose] public section

namespace Thin.Trace

variable {V : Type} {A B P : Trace V} {a b c d u v x y z : V}

theorem Apart.swap (h : Apart A B) : Apart B A := fun _ p q => h q p

def cat (A B : Trace V) (d : A.Apart B) : Trace V where
  n := A.n + B.n
  f i := if i < A.n then A.f i else B.f (i-A.n)
  pos := by have := A.pos; omega
  unique := by
    intro i j hi hj e
    split at e <;> split at e
    · exact A.unique (by omega) (by omega) e
    · exact False.elim (d ⟨i,by omega,e⟩ ⟨_,by omega,rfl⟩)
    · exact False.elim (d ⟨j,by omega,rfl⟩ ⟨_,by omega,e⟩)
    · have := B.unique (by omega) (by omega) e
      omega

theorem cat_first (d : A.Apart B) : (A.cat B d).first = A.first := by
  simp only [first,cat,ite_eq_left A.pos]

theorem cat_last (d : A.Apart B) : (A.cat B d).last = B.last := by
  have := B.pos
  unfold last cat
  dsimp only
  rw [ite_eq_right (by omega),show A.n + B.n - 1 - A.n = B.n - 1 by omega]

theorem cat_has (d : A.Apart B) : (A.cat B d).Has x ↔ A.Has x ∨ B.Has x := by
  constructor
  · rintro ⟨i,hi,e⟩
    change i < A.n + B.n at hi
    dsimp only [cat] at e
    split at e
    · exact .inl ⟨_,by omega,e⟩
    · exact .inr ⟨_,by omega,e⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),ite_eq_left hi⟩
  exact ⟨A.n+i,Nat.add_lt_add_left hi _,by
    dsimp only [cat]
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]⟩

theorem cat_step (d : A.Apart B) : (A.cat B d).Step u v ↔
    A.Step u v ∨ B.Step u v ∨ Ends A.last B.first u v := by
  constructor
  · rintro ⟨i,j,hi,hj,h,rfl,rfl⟩
    change i < A.n+B.n at hi
    change j < A.n+B.n at hj
    unfold Beside at h
    dsimp only [cat]
    split <;> split
    · exact .inl ⟨i,j,by omega,by omega,h,rfl,rfl⟩
    · right; right; left
      exact ⟨congrArg A.f (show i=A.n-1 by omega),congrArg B.f (show j-A.n=0 by omega)⟩
    · right; right; right
      exact ⟨congrArg B.f (show i-A.n=0 by omega),congrArg A.f (show j=A.n-1 by omega)⟩
    · exact .inr (.inl ⟨i-A.n,j-A.n,by omega,by omega,by unfold Beside; omega,rfl,rfl⟩)
  have first : (A.cat B d).Step A.last B.first := by
    have := A.pos
    have := B.pos
    dsimp only [Step,cat,last,Trace.first]
    exact ⟨A.n-1,A.n,by omega,by omega,.inl (by omega),
      by rw [ite_eq_left (by omega)],by rw [ite_eq_right (by omega),Nat.sub_self]⟩
  rintro (⟨i,j,hi,hj,h,rfl,rfl⟩|⟨i,j,hi,hj,h,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · dsimp only [Step,cat]
    exact ⟨i,j,by omega,by omega,h,ite_eq_left hi,ite_eq_left hj⟩
  · dsimp only [Step,cat]
    exact ⟨A.n+i,A.n+j,by omega,by omega,by unfold Beside at *; omega,
      by rw [ite_eq_right (by omega),Nat.add_sub_cancel_left],
      by rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]⟩
  · exact first
  exact first.symm

theorem cat_edge (d : A.Apart B) : (A.cat B d).Edge u v ↔
    A.Step u v ∨ B.Step u v ∨ Ends A.last B.first u v ∨ Ends A.first B.last u v := by
  constructor
  · intro e
    rcases e.split with f | t
    · rcases (cat_step d).1 f with q | q | q
      · exact .inl q
      · exact .inr (.inl q)
      exact .inr (.inr (.inl q))
    rw [cat_first,cat_last] at t
    exact .inr (.inr (.inr t))
  have edge := (A.cat B d).close
  rw [cat_first,cat_last] at edge
  rintro (t | t | t | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ((cat_step d).2 (.inl t)).edge
  · exact ((cat_step d).2 (.inr (.inl t))).edge
  · exact ((cat_step d).2 (.inr (.inr t))).edge
  · exact edge
  exact edge.symm

def one (x : V) : Trace V where
  n := 1
  f _ := x
  pos := by decide
  unique := by intros; omega

theorem one_has : (one x).Has u ↔ u = x := by
  constructor
  · rintro ⟨_,_,e⟩
    exact e.symm
  rintro rfl
  exact (one _).begin_mem

theorem one_no_step : ¬ (one x).Step u v := by
  rintro ⟨i,j,hi,hj,h,_⟩
  change i < 1 at hi
  change j < 1 at hj
  unfold Beside at h
  omega

def trim (A : Trace V) (h : 1 < A.n) : Trace V where
  n := A.n-1
  f := A.f
  pos := by omega
  unique := fun _ _ hi hj e => A.unique (by omega) (by omega) e

theorem trim_has (h : 1 < A.n) : (A.trim h).Has u ↔ A.Has u ∧ u ≠ A.last := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i < A.n-1 at hi
    refine ⟨⟨i,by omega,rfl⟩,?_⟩
    intro e
    have := A.unique (show i<A.n by omega) (show A.n-1<A.n by omega) e
    omega
  rintro ⟨⟨i,hi,rfl⟩,ne⟩
  have : i ≠ A.n-1 := fun e => ne (congrArg A.f e)
  exact ⟨i,show i<A.n-1 by omega,rfl⟩

theorem trim_step (h : 1 < A.n) : (A.trim h).Step u v ↔ A.Step u v ∧ u ≠ A.last ∧ v ≠ A.last := by
  constructor
  · intro e
    refine ⟨?_,((trim_has h).1 e.edge.left).2,((trim_has h).1 e.edge.right).2⟩
    obtain ⟨i,j,hi,hj,t,a,b⟩ := e
    change i < A.n-1 at hi
    change j < A.n-1 at hj
    exact ⟨i,j,by omega,by omega,t,a,b⟩
  rintro ⟨⟨i,j,hi,hj,t,rfl,rfl⟩,ni,nj⟩
  have : i ≠ A.n-1 := fun e => ni (congrArg A.f e)
  have : j ≠ A.n-1 := fun e => nj (congrArg A.f e)
  exact ⟨i,j,show i<A.n-1 by omega,show j<A.n-1 by omega,t,rfl,rfl⟩

theorem peel (h : A.Edge x y) (g : A.Edge z y) (ne : x ≠ z) :
    ∃ P : Trace V, P.n + 1 = A.n ∧ P.first = x ∧ P.last = z ∧
      (∀ u, P.Has u ↔ A.Has u ∧ u ≠ y) ∧
      (∀ u v, P.Step u v ↔ A.Edge u v ∧ u ≠ y ∧ v ≠ y) := by
  obtain ⟨B,n,hx,hy,mem,edge⟩ := cut h
  have f := (edge z y).2 g
  have nz : z ≠ B.first := hx.symm ▸ Ne.symm ne
  have step : B.Step z y := by
    rcases f.split with s | ⟨p,_⟩ | ⟨p,q⟩
    · exact s
    · exact False.elim (nz p)
    exact False.elim (nz (p.trans (hy.trans q)))
  obtain ⟨i,j,hi,hj,d,ei,ej⟩ := step
  have je : j = B.n-1 := B.unique hj (by have := B.pos; omega) (ej.trans hy.symm)
  unfold Beside at d
  have long : 1 < B.n := by omega
  refine ⟨B.trim long,show B.n-1+1 = A.n by omega,hx,?_,?_,?_⟩
  · exact (congrArg B.f (show B.n-1-1 = i by omega)).trans ei
  · intro u
    rw [trim_has,hy,mem]
  intro u v
  rw [trim_step,hy,← edge]
  constructor
  · exact fun p => ⟨p.1.edge,p.2⟩
  rintro ⟨e,hu,hv⟩
  refine ⟨?_,hu,hv⟩
  rcases e.split with t | ⟨_,q⟩ | ⟨q,_⟩
  · exact t
  · exact False.elim (hv (q.trans hy))
  exact False.elim (hu (q.trans hy))

end Thin.Trace
