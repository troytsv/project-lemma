import GapPassFrontSheet
namespace Screen.Coast.Wing
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open CrestPass Narrow Narrow.Shore
namespace Front
variable {u b q : Nat}


structure UnitLine (a c k n t u : Nat) (P : Board) : Prop extends Lower a c P where
  range : bounds n t u
  top : ∀ z,4*a<z →
    (P z ↔ 4*a+2≤z ∧ z≤4*a+k+t ∧ z≠4*a+k+u+1)

theorem UnitLine.line (s : Bounds a c k n) (h : UnitLine a c k n t u P) : Line a c n P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  refine ⟨h.toLower,?_,?_⟩
  · intro j l u e;rw [h.top _ (by omega),h.top _ (by omega)];omega
  have e:=countSlot (P:=P) (x:=4*a+k+u+1) (Nat.le_refl (4*a+2))
    (by omega : 4*a+2≤4*a+k+t+1) (by omega : 4*a+k+t+1≤5*a+1)
    (by intro z l u;rw [h.top _ (by omega)];omega)
  have :=s.odd
  split at e <;>omega

theorem UnitLine.high (s : Bounds a c k n) (m : Mirror a c n)
    (h : UnitLine a c k n t u P) (p : P x) (l : 4*a<x) (w : x≠4*a+u) :
    Answer a c P x (4*a+u) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  have z:=(h.top x l).mp p
  have y:=(h.top (4*a+u) (by omega)).mpr (by omega)
  obtain ⟨keep,drop,e⟩:=Tandem.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p y w c
  let R:=duo a c P x (4*a+u)
  have r : Lower a c R :=
    ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),fun z l u=>(keep _ u).mpr (h.q _ l u),
      fun z b=>h.cap _ b.1.1⟩
  have eq:=e (4*a+2) (5*a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have :=(h.line s).e
  have even : pop R (4*a+2) (5*a+1)%2=0:=by unfold R;omega
  refine ⟨p,⟨y,by unfold D;omega⟩,?_⟩
  by_cases at2 : x=4*a+2
  · subst x
    refine Sheet.loss s m (P:=R) (k:=k) (t:=t) (u:=u) ⟨r,h.range,?_,even⟩
    intro z l
    by_cases g : z≤5*a
    · unfold R;rw [drop z (by omega),h.top _ l];omega
    exact iff_of_false (fun b=>by have :=h.cap _ b.1.1;omega) (by omega)
  refine m r ?_ even
  intro z b d v f
  have q : R (4*a+2) := (drop _ (by omega)).mpr ⟨(h.top _ (by omega)).mpr (by omega),by omega⟩
  by_cases d : 2<z
  · exact False.elim (f _ (by omega) d q)
  omega

theorem UnitLine.rule (s : Bounds a c k n) (m : Mirror a c n)
    (h : UnitLine a c k n t u P) (ql:n-2≤q) (qu:q≤n) (ev:q%2=0) (tq:q=n ∨ t≤q) :
    Fixed a c n P 0 (lowReply a q u) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  refine ⟨fun z l u v=>(h.line s).below s z (by omega) ⟨h.q _ (by omega) (by omega),v⟩,?_⟩
  intro z l p _
  unfold lowReply
  split
  next d =>
    by_cases qq : q=n
    · subst q
      obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
      exact ((h.pass s (by omega) (by omega) (by omega : n<b) (by omega) (.inr rfl)
        ((h.line s).even (by omega) (Nat.le_refl n) s.e)).flip (by unfold D;omega)).2.2
    have b:=h.q (3*a+q) (by omega) (by omega)
    let R:=duo a c P z (3*a+q)
    refine xEven (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
      ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p b (by omega) h.opening c) ?_
    · intro y v;by_cases r:y≤4*a
      · exact .inl r
      have :=(h.top _ (by omega)).mp v.1.1
      have w:=v.2;unfold D at w;omega
    · rw [Tandem.stripCount R (Nat.le_refl _) (by omega : 4*a+2≤4*a+q)
        (by omega) (by intro y b w;unfold R duo cut D;rw [h.top y (by omega)];omega)]
      omega
    rw [pop0 (by intro y b w v;exact v ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)]
    omega
  split
  next e =>
    subst z
    exact ((h.high s m ((h.top (4*a+2) (by omega)).mpr (by omega)) (by omega) (by omega)).flip
      (by unfold D;omega)).2.2
  next v => exact (h.high s m p (by omega) v).2.2

#print axioms UnitLine.rule
end Front
end
end Screen.Coast.Wing
