import NearLineMiddleFlexCTallRun
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

theorem cutPair (s : Size a c) (f : Flex a c i P) (u : t<c-2) (o : t%2=1)
    (gone : ¬P (3*a+(t-1))) (l : 2≤w) (h : w<t-1) (d : w%2=0)
    (fault : ¬(P (3*a+w) ↔ P (3*a+w+1))) (al : pairs P (3*a+(w+2)) (3*a+(t-1))) :
    Quiet a c P (2*a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let A := filled a c P
  have g : Scar a c i A := fill s f.toCore f.roof
  let b := a+(c-1+w)
  have be : b=a+(c-1+w) := rfl
  let Q := duo a c P (2*a+t) b
  let T := duo a c A (2*a+t) b
  have ft : Frame a c T := duoFrame g.toFrame (by omega) (by omega)
  let R : Board := fun z => T z ∧ (z<3*a ∨ z=3*a+w ∨ 3*a+(w+2)≤z ∧ z<3*a+(t-1) ∧ P z)
  have rt : Frame a c R := by
    refine ⟨⟨fun _ p=>ft.field.1 _ p.1,by intro _ p;omega,?_⟩,
      fun z j p=>⟨ft.base _ j p,.inl (by omega)⟩⟩
    intro y p x m k
    by_cases q : x=y
    · exact q.symm ▸ p
    exact ⟨ft.field.2.2 _ p.1 _ m k,.inl (by have := p.2;unfold D at k;omega)⟩
  have shape : ∀ z, 3*a≤z → (R z ↔ z=3*a+w ∨ 3*a+(w+2)≤z ∧ z<3*a+(t-1) ∧ P z) := by
    intro z j
    refine ⟨fun p=>p.2.resolve_left (by omega),fun r=>⟨?_,.inr r⟩⟩
    unfold T;rw [duoEq];unfold D
    exact ⟨g.lowD _ (by omega) (by omega),by omega⟩
  have real : ∀ z, 3*a≤z → (Q z ↔ 3*a+w≤z ∧ z<3*a+(t-1) ∧ P z) := by
    intro z j;unfold Q;rw [duoEq];unfold D
    have : P z → z≠3*a+(t-1) := fun p e=>gone (e ▸ p)
    constructor
    · rintro ⟨p,h⟩;have := this p;exact ⟨by omega,by omega,p⟩
    intro y;exact ⟨y.2.2,by omega⟩
  have lower : ∀ z, z<3*a → (Q z ↔ R z) := by
    intro z h;unfold Q R T;rw [and_iff_left (.inl h),duoEq,duoEq]
    have : A z ↔ P z := or_iff_left (by omega)
    rw [this]
  have m : Hinge.Shift a c t w R := by
    refine ⟨rt,l,d,h,u,o,?_,?_,(shape _ (by omega)).mpr (.inl rfl),?_,?_⟩
    · intro z h;rw [←lower _ (by omega)];unfold Q
      rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
    · intro z h;rw [←lower _ (by omega)];unfold Q;rw [duoEq];unfold D
      exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s (by omega) (by omega),by omega⟩⟩
    · intro z j v e;rw [shape _ (by omega),shape _ (by omega),al z j v e]
      exact ⟨fun y=>.inr ⟨by omega,by omega,(y.resolve_left (by omega)).2.2⟩,
        fun y=>.inr ⟨j,v,(y.resolve_left (by omega)).2.2⟩⟩
    intro z p;rcases p.2 with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr ⟨h.1,h.2.1⟩)
  apply refute (y:=b)
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  change Loss a c off Q
  have sw : Hinge.GuardedLaw a c := Switch.guarded s
  by_cases p : P (3*a+w)
  · have np : ¬P (3*a+w+1) := fun e=>fault (iff_of_true p e)
    have eq : Q=R := by
      funext z;apply propext
      by_cases g : z<3*a
      · exact lower _ g
      rw [real _ (by omega),shape _ (by omega)]
      constructor
      · rintro ⟨j,k,r⟩
        have : z≠3*a+w+1 := fun e=>np (e ▸ r)
        by_cases e : z=3*a+w
        · exact .inl e
        exact .inr ⟨by omega,k,r⟩
      rintro (rfl|⟨l,h,p⟩)
      · exact ⟨by omega,by omega,p⟩
      exact ⟨by omega,h,p⟩
    rw [eq];exact Hinge.shiftLaw s (lowLaw s) (Table.highRule s) sw m
  have np : P (3*a+w+1) := Classical.byContradiction (fun e=>fault (iff_of_false p e))
  refine Bridge.BridgePair.complete s sw (P:=R) (t:=c-1+w) (l:=t) (w:=w)
    ⟨m.panel s,duoFrame f.toFrame (by omega) (by omega),?_,?_,?_⟩
  · rw [real _ (by omega)];simp [p]
  · rw [real _ (by omega)];exact ⟨by omega,by omega,np⟩
  intro z j v;by_cases g : z<3*a
  · exact lower _ g
  rw [real _ (by omega),shape _ (by omega)]
  exact ⟨fun z=>.inr ⟨by omega,z.2⟩,fun y=>⟨by omega,(y.resolve_left j).2⟩⟩


theorem frontEven (s : Size a c) (t1 : t%2=1) (u : t<c-2) (d : ¬P (3*a+(t-1)))
    (h : ∃ r,c-4≤r ∧ Trace P (3*a) (3*a+r) 3 ∧ (r=c-4 → P (3*a+r))) :
    pop P (3*a) (3*a+(t-1))%2=0 := by
  have :=s.offset
  obtain ⟨r,l,g,p⟩:=h
  have : r≠t-1 := by
    intro m
    rw [←m] at d
    exact d (p (by omega))
  exact boundary g (by omega) (by omega) d

theorem aligned (t1 : t%2=1) (al : pairs P (3*a+2) (3*a+(t-1)))
    (b : pop P (3*a) (3*a+(t-1))%2=0 ∨ (P (3*a) ↔ P (3*a+1))) :
    pairs P (3*a) (3*a+(t-1)) := by
  intro z l h o
  by_cases e : z=3*a
  · subst z
    rcases b with b|b
    · have := al.even (by omega)
      rw [Gap.add _ (j:=3*a+2) (by omega) (by omega),
        pop,ite_eq_left (by omega),pop,ite_eq_left (by omega),
        pop0 (by intros;omega)] at b
      by_cases q : P (3*a)
      · rw [bit1 q] at b;exact iff_of_true q (Classical.byContradiction fun p=>by rw [bit0 p] at b;omega)
      rw [bit0 q] at b;exact iff_of_false q (fun p=>by rw [bit1 p] at b;omega)
    exact b
  exact al _ (by omega) h (by omega)

theorem ordinary (s : Size a c) (f : Flex a c (a-4) P) (n : ¬P (3*a-3))
    (m : P (3*a-2) ↔ P (3*a-1))
    (h : (∃ r,c-4≤r ∧ Trace P (3*a) (3*a+r) 3 ∧ (r=c-4 → P (3*a+r))) ∨
       (P (3*a) ↔ P (3*a+1))) (u : t<c-2) :
    Quiet a c P (2*a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases y : t%2=0 ∨ P (3*a+(t-1))
  · exact f.shallow s u y
  have o : t%2=1 := by omega
  have d : ¬P (3*a+(t-1)) := fun v=>y (.inr v)
  rcases Flex.lastFault (P:=P) (a:=a) (n:=t) (w:=2) o (by omega) rfl with al | ⟨w,l,h,d',z,r⟩
  case inr => exact cutPair s f u o d l h d' z r
  exact hingeEnd s f.toCore (Switch.guarded s) n m (by omega) u o d
    (aligned o al (h.imp_left (frontEven s o u d)))

theorem fourNear (s : Size a c) (cl : CanLaw a c) (f : Four a c (a-4) P)
    (tr : Run3 a c P) (u : t<c-2) : Quiet a c P (2*a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨f,z,y,x,h⟩:=f
  by_cases v : t%2=0 ∨ P (3*a+(t-1))
  · exact f.shallow s u v
  have o : t%2=1 := by omega
  have d : ¬P (3*a+(t-1)) := fun w=>v (.inr w)
  by_cases e : t=c-3
  · subst t;exact smallEnd s f.toCore y z
  by_cases g : c-5≤t
  · exact refute (f.pen s (pen s) (by omega) o z (by omega))
  by_cases b : t=1
  · subst t;exact Flex.one s ⟨f.toCore,z,y,d,f.pin,h,f.roof⟩ x
  rcases Flex.lastFault (P:=P) (a:=a) (n:=t) (w:=2) o (by omega) rfl with al | ⟨w,l,h,d',v,r⟩
  case inr => exact cutPair s f u o d l h d' v r
  exact cl f.toCore f.roof (h rfl) x (iff_of_false z y) (by omega) o (by omega) d
    (aligned o al (.inl (boundary tr (by omega) (by omega) d)))

#print axioms ordinary
#print axioms fourNear
end Tall
end
end NearPass.Index
