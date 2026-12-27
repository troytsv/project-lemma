module

public import Proof.Splice

@[expose] public section

namespace Thin.Trace

variable {V : Type} {A B : Trace V} {u v b c x y : V}

/-- Subdivide the single undirected edge u--v, in order u,c,b,v.
    No orientation or origin is assumed on the original cyclic order. -/
structure Detour (A B : Trace V) (u v b c : V) : Prop where
  size : B.n=A.n+2
  mem : ∀ x, B.Has x ↔ A.Has x ∨ x=b ∨ x=c
  edges : ∀ x y, B.Edge x y ↔ (A.Edge x y ∧ ¬ Ends u v x y) ∨
    Ends b c x y ∨ Ends v b x y ∨ Ends u c x y

theorem detour (n : 3≤A.n) (e : A.Edge u v)
    (m : ¬ A.Has b) (l : ¬ A.Has c) (h : b≠c) :
    ∃ B, Detour A B u v b c := by
  obtain ⟨P,np,pu,pv,pm,pe⟩ := cut e
  have d : (one b).Apart (one c) := by
    intro x i j
    exact h ((one_has.1 i).symm.trans (one_has.1 j))
  have a : P.Apart ((one b).cat (one c) d) := by
    intro x i j
    rw [cat_has,one_has,one_has] at j
    rcases j with rfl | rfl
    · exact m ((pm x).1 i)
    exact l ((pm x).1 i)
  refine ⟨P.cat _ a,?_⟩
  constructor
  · change P.n + (1+1) = _
    rw [np]
  · intro x
    rw [cat_has,cat_has,one_has,one_has,pm]
  intro x y
  rw [cat_edge,cat_step,cat_first,cat_last,step_of_large (by omega),pu,pv,pe]
  simp only [one_no_step,false_or]
  rfl

theorem Detour.keep (s : Detour A B u v b c) (e : A.Edge x y) (h : ¬ Ends u v x y) :
    B.Edge x y := (s.edges x y).2 (.inl ⟨e,h⟩)

theorem Detour.middle (s : Detour A B u v b c) : B.Edge b c :=
  (s.edges b c).2 (.inr (.inl (.inl ⟨rfl,rfl⟩)))

theorem Detour.legal (s : Detour A B u v b c) {R : V → V → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x) (pa : ∀ ⦃x y⦄, A.Edge x y → R x y)
    (uc : R u c) (cb : R c b) (bv : R b v) : ∀ ⦃x y⦄, B.Edge x y → R x y := by
  intro x y e
  rcases (s.edges x y).1 e with t|t|t|t
  · exact pa t.1
  · exact t.use sym (sym cb)
  · exact t.use sym (sym bv)
  exact t.use sym uc

theorem Link.length (s : A.Link u v b) : 3≤A.n := by
  obtain ⟨P,np,pu,pb,_,_⟩ := peel s.1 s.2.1 s.2.2
  have : 0 ≠ P.n-1 := fun h => s.2.2 (pu.symm.trans ((congrArg P.f h).trans pb))
  omega

end Thin.Trace
