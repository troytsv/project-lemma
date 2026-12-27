module

public import Proof.Segments

@[expose] public section

namespace Thin.Trace

theorem backwards {V : Type} (A : Trace V) :
    ∃ B : Trace V, B.first = A.last ∧ B.last = A.first ∧
      (∀ p, B.Has p ↔ A.Has p) ∧ (∀ p q, B.Step p q ↔ A.Step p q) := by
  let B : Trace V := {
    n := A.n
    f := fun i => A.f (A.n-1-i)
    pos := A.pos
    unique := by
      intro i j hi hj e
      have eq : A.f (A.n-1-i) = A.f (A.n-1-j) := e
      have := A.unique (by omega) (by omega) eq
      omega
  }
  refine ⟨B,rfl,?_,?_,?_⟩
  · change A.f (A.n-1-(A.n-1)) = A.f 0
    rw [Nat.sub_self]
  · intro p
    dsimp only [B,Has]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨A.n-1-i,by omega,e⟩
    rintro ⟨i,hi,e⟩
    exact ⟨A.n-1-i,by omega,by rw [show A.n-1-(A.n-1-i) = i by omega,e]⟩
  intro p q
  dsimp only [B,Step]
  constructor
  · rintro ⟨i,j,hi,hj,b,e,f⟩
    exact ⟨A.n-1-i,A.n-1-j,by omega,by omega,by unfold Beside at *; omega,e,f⟩
  rintro ⟨i,j,hi,hj,b,e,f⟩
  exact ⟨A.n-1-i,A.n-1-j,by omega,by omega,by unfold Beside at *; omega,
    by rw [show A.n-1-(A.n-1-i) = i by omega,e],
    by rw [show A.n-1-(A.n-1-j) = j by omega,f]⟩

variable {V : Type}

private theorem sameListing {A B : Trace V} (size : A.n = B.n) (read : A.f = B.f) :
    A = B := by
  cases A with
  | mk n f _ _ =>
    cases B with
    | mk m g _ _ =>
      change n = m at size
      change f = g at read
      subst m
      subst g
      rfl

-- Split immediately before index k. Both pieces are nonempty, and their
-- concatenation agrees with the old reading function even beyond its end.
private theorem pieces (A : Trace V) (k : Nat) (pos : 0 < k) (top : k < A.n) :
    ∃ (L R : Trace V) (d : L.Apart R),
      L.cat R d = A ∧ L.last = A.f (k-1) ∧ R.first = A.f k := by
  let L : Trace V :=
    ⟨k,A.f,pos,fun _ _ hi hj e => A.unique (by omega) (by omega) e⟩
  let R : Trace V := ⟨A.n-k,fun i => A.f (k+i),by omega,by
    intro i j hi hj e
    have eq : A.f (k+i) = A.f (k+j) := e
    have := A.unique (by omega) (by omega) eq
    omega⟩
  have d : L.Apart R := by
    rintro p ⟨i,hi,a⟩ ⟨j,hj,b⟩
    change i < k at hi
    change j < A.n-k at hj
    have eq : A.f i = A.f (k+j) := a.trans b.symm
    have := A.unique (by omega) (by omega) eq
    omega
  refine ⟨L,R,d,?_,rfl,rfl⟩
  apply sameListing
  · change k + (A.n-k) = A.n
    omega
  funext i
  change (if i < k then A.f i else A.f (k+(i-k))) = A.f i
  split
  · rfl
  exact congrArg A.f (by omega)

private def Inserted (A B : Trace V) (x y : V) : Prop :=
  ∃ C : Trace V, C.first = A.first ∧ C.last = A.last ∧
    (∀ p, C.Has p ↔ A.Has p ∨ B.Has p) ∧
    ∀ p q, C.Step p q ↔ (A.Step p q ∧ ¬ Ends x y p q) ∨ B.Step p q ∨
      Ends x B.first p q ∨ Ends B.last y p q

private theorem betweenPieces {L R B : Trace V} (d : L.Apart R)
    (dis : (L.cat R d).Apart B) : Inserted (L.cat R d) B L.last R.first := by
  have lb : L.Apart B := fun _ l b => dis ((cat_has d).2 (.inl l)) b
  have apart : (L.cat B lb).Apart R := by
    intro x hx r
    rcases (cat_has lb).1 hx with l|b
    · exact d l r
    exact dis ((cat_has d).2 (.inr r)) b
  refine ⟨(L.cat B lb).cat R apart,by simp only [cat_first],by simp only [cat_last],?_,?_⟩
  · intro p
    rw [cat_has apart,cat_has lb,cat_has d]
    constructor
    · rintro ((l|b)|r)
      · exact .inl (.inl l)
      · exact .inr b
      exact .inl (.inr r)
    rintro ((l|r)|b)
    · exact .inl (.inl l)
    · exact .inr r
    exact .inl (.inr b)
  intro p q
  have kept : ((L.cat R d).Step p q ∧ ¬ Ends L.last R.first p q) ↔
      L.Step p q ∨ R.Step p q := by
    rw [cat_step d]
    constructor
    · rintro ⟨l|r|join,ne⟩
      · exact .inl l
      · exact .inr r
      exact False.elim (ne join)
    rintro (l|r)
    · refine ⟨.inl l,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact d l.edge.right R.begin_mem
      exact d l.edge.left R.begin_mem
    refine ⟨.inr (.inl r),?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact d L.end_mem r.edge.left
    exact d L.end_mem r.edge.right
  rw [cat_step apart,cat_step lb,cat_last lb,kept]
  constructor
  · rintro ((l|b|a)|r|z)
    · exact .inl (.inl l)
    · exact .inr (.inl b)
    · exact .inr (.inr (.inl a))
    · exact .inl (.inr r)
    exact .inr (.inr (.inr z))
  rintro ((l|r)|b|a|z)
  · exact .inl (.inl l)
  · exact .inr (.inl r)
  · exact .inl (.inr (.inl b))
  · exact .inl (.inr (.inr a))
  exact .inr (.inr z)

private theorem atIndex {A B : Trace V} (d : A.Apart B)
    (k : Nat) (pos : 0 < k) (top : k < A.n) :
    Inserted A B (A.f (k-1)) (A.f k) := by
  obtain ⟨L,R,apart,eq,l,r⟩ := pieces A k pos top
  rw [← l,← r,← eq]
  apply betweenPieces
  rw [eq]
  exact d

private theorem exchange (a b p q : V) : Ends a b p q ↔ Ends b a p q :=
  or_comm

/-- Replace a specified step with a disjoint listing and its two joins.
    The x end always meets the first vertex of B, in either orientation. -/
theorem insert {A B : Trace V} {x y : V} (d : A.Apart B) (e : A.Step x y) :
    ∃ C : Trace V, C.first = A.first ∧ C.last = A.last ∧
      (∀ p, C.Has p ↔ A.Has p ∨ B.Has p) ∧
      ∀ p q, C.Step p q ↔ (A.Step p q ∧ ¬ Ends x y p q) ∨ B.Step p q ∨
        Ends x B.first p q ∨ Ends B.last y p q := by
  change Inserted A B x y
  obtain ⟨i,j,hi,hj,h,rfl,rfl⟩ := e
  rcases h with up|down
  · rw [show i = j-1 by omega]
    exact atIndex d j (by omega) hj
  obtain ⟨D,df,dl,mem,step⟩ := backwards B
  have ad : A.Apart D := fun p a b => d a ((mem p).1 b)
  have result := atIndex ad i (by omega) hi
  rw [show i-1 = j by omega] at result
  obtain ⟨C,cf,cl,has,edges⟩ := result
  refine ⟨C,cf,cl,fun p => by rw [has,mem],?_⟩
  intro p q
  rw [edges,step,df,dl,exchange (A.f j) (A.f i),exchange (A.f j) B.last,
    exchange B.first (A.f i)]
  exact or_congr Iff.rfl (or_congr Iff.rfl or_comm)

end Thin.Trace
