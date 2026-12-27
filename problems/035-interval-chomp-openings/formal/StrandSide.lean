import StrandBare

namespace Interval.Strand
noncomputable section
variable {a c x y : Nat} {P : Board}

def ground (a : Nat) (P : Board) (z : Nat) := P z ∧ z≠a-1

structure Side (a c : Nat) (P : Board) : Prop where
  zone : ∀ z, P z → z≤c ∨ z=a-1 ∨ (a+2≤z ∧ z<a+c)
  pins : P 0 ∧ P 1 ∧ P 2 ∧ P (a-1)
  link : P 3 ∨ (∀ z, a+3≤z → P z → False)
  level : pop (ground a P) 3 (a+3)%2=0
  high : pop P (a+3) (a+c)%2=0

theorem Side.step (s : Size a c) (g : Side a c P)
    (px : ground a P x) (py : ground a P y) (d : x≠y)
    (j : (3≤x ∧ x<a+3 ∧ 3≤y ∧ y<a+3 ∧
       (x=3 ∨ y=3 ∨ ∀ z, a+3≤z → P z → False)) ∨
       (a+3≤x ∧ x<a+c ∧ a+3≤y ∧ y<a+c)) :
    Side a c (duo a c P x y) := by
  have := s.bound;have := s.line
  have := px.2;have := py.2
  have same : ∀ z, z≤2 ∨ z=a-1 → (duo a c P x y z ↔ P z) := by
    intro z e;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega)
  obtain ⟨r,t,u,v⟩ := g.pins
  have fixed : duo a c P x y 0 ∧ duo a c P x y 1 ∧ duo a c P x y 2 ∧ duo a c P x y (a-1) :=
    ⟨(same _ (by omega)).mpr r,(same _ (by omega)).mpr t,(same _ (by omega)).mpr u,
      (same _ (by omega)).mpr v⟩
  have sh : ∀ z, duo a c P x y z → z≤c ∨ z=a-1 ∨ (a+2≤z ∧ z<a+c) := fun _ h => g.zone _ h.1.1
  rcases j with ⟨l,h,i,k,cases⟩|⟨l,h,i,k⟩
  · have none : ∀ z, a+3≤z → ¬duo a c P x y z := by
      intro z w q
      obtain ⟨m,o⟩ := (duo_eq ..).mp q
      have := g.zone _ m
      unfold Gone D at o
      rcases cases with e|e|e
      · omega
      · omega
      exact e _ w m
    refine ⟨sh,fixed,.inr none,?_,by rw [pop0 (by intro z e _;exact none z e)]⟩
    have e : ground a (duo a c P x y) = duo a c (ground a P) x y := by
      funext z;apply propext
      unfold ground;rw [duo_eq,duo_eq];simp [and_right_comm]
    rw [e]
    have := dropTwo (a:=a) (c:=c) l h i k px py d (by omega)
    have := g.level;omega
  refine ⟨sh,fixed,.inl ⟨⟨g.link.resolve_right (fun f => f _ l px.1),by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩
  · rw [popEq (Q:=ground a P) (by
      intro z _ n;unfold ground;rw [duo_eq];exact and_congr_left (fun _=> and_iff_left (by unfold Gone D;omega)))]
    exact g.level
  have := dropTwo (a:=a) (c:=c) l h i k px.1 py.1 d (by omega)
  have := g.high;omega

theorem Side.quit (s : Size a c) (g : Side a c P)
    (v : x≤2 ∨ x=a-1) : mark a (cut a c P x) := by
  have := s.bound;have := s.line
  obtain ⟨p,q,r,t⟩ := g.pins
  by_cases f : x=0
  · subst x;exact quitZero s t
  refine .inr ⟨⟨p,by unfold D;omega⟩,?_⟩
  by_cases w : x=a-1
  · exact .inl ⟨fun u => u.2 (.inl w),fun u => by have := g.zone _ u.1;omega⟩
  refine .inr ⟨?_,?_,fun u => by have := g.zone _ u.1;omega,fun u => u.2 (by unfold D;omega)⟩
  · intro h
    rcases show x=1 ∨ x=2 by omega with rfl|rfl
    · exact (h.mpr ⟨r,by unfold D;omega⟩).2 (.inl rfl)
    exact (h.mp ⟨q,by unfold D;omega⟩).2 (.inl rfl)
  intro h;have := g.zone _ (h.mp ⟨t,by unfold D;omega⟩).1;omega

theorem Side.loss (s : Size a c) (w : Side a c P) : Loss a c (mark a) P := by
  have := s.bound;have := s.line
  refine sustained P (Side a c) _ (a+c) ?_ w
  intro Q g
  refine ⟨fun z t => by have := g.zone _ t;omega,?_,?_⟩
  · obtain ⟨p,q,r,t⟩ := g.pins
    rintro (⟨f,_⟩|⟨_,⟨n,_⟩|⟨x,_⟩⟩)
    · exact f p
    · exact n t
    exact x (iff_of_true q r)
  intro x p
  by_cases v : x≤2 ∨ x=a-1
  · exact .inl (g.quit s v)
  right
  have px : ground a Q x := ⟨p,by omega⟩
  by_cases t : x<a+3
  · have l : 3≤x := by omega
    obtain ⟨y,u,k,py,d⟩ := popOther l t px g.level
    by_cases e : x=3 ∨ ∀ z, a+3≤z → Q z → False
    · exact ⟨y,⟨py.1,by unfold D;omega⟩,.inl (g.step s px py (Ne.symm d)
        (.inl ⟨l,t,u,k,e.imp_right fun f => .inr f⟩))⟩
    have m : ground a Q 3 := ⟨g.link.resolve_right fun f => e (.inr f),by omega⟩
    exact ⟨3,⟨m.1,by unfold D;omega⟩,.inl (g.step s px m (fun v => e (.inl v))
      (.inl ⟨l,t,by omega,by omega,.inr (.inl rfl)⟩))⟩
  have :=g.zone x p
  have l : a+3≤x := by omega
  have r : x<a+c := by omega
  obtain ⟨y,u,k,py,d⟩ := popOther l r p g.high
  exact ⟨y,⟨py,by unfold D;omega⟩,.inl (g.step s px (y:=y) ⟨py,by omega⟩ (Ne.symm d)
    (.inr ⟨l,r,u,k⟩))⟩
#print axioms Side.loss
end
end Interval.Strand
