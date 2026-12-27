import NearLineMiddleFlexCSpec
import NearLineMiddlePassDoubleHinge
import NearLineMiddleSwitchHinge
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Flex

theorem lastFault (o : t%2=1) (u : t≤w+n) (d : w%2=0) :
    pairs P (3*a+w) (3*a+(t-1)) ∨
    ∃ v, w≤v ∧ v<t-1 ∧ v%2=0 ∧ ¬(P (3*a+v) ↔ P (3*a+v+1)) ∧
      pairs P (3*a+(v+2)) (3*a+(t-1)) := by
  induction n generalizing w with
  | zero => exact .inl (by intro z l h;omega)
  | succ n ih =>
    by_cases h : w<t-1
    · rcases ih (w:=w+2) (by omega) (by omega) with m | ⟨v,g⟩
      · by_cases e : P (3*a+w) ↔ P (3*a+w+1)
        · left;intro z l b j
          by_cases y : z=3*a+w
          · exact y.symm ▸ e
          exact m z (by omega) b (by omega)
        exact .inr ⟨w,by omega,h,d,e,m⟩
      exact .inr ⟨v,by omega,g.2⟩
    exact .inl (by intro z l h;omega)

theorem switchPair (s : Size a c) (f : Deck a c i P) (u : t<c-2) (o : t%2=1)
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

#print axioms switchPair
end Flex
end
end NearPass.Index
