import NearLineMiddlePassApexClear
namespace NearPass.Apex
open Interval NearRim Band Hall Index
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem freeB0 (s : Size a c) (f : Frame a c P) (b : P a)
    (h : ∀ z, a+k a c+2≤z → z<2*a → P z)
    (e : U a P (c-2)%2=0) : AFree a c P := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  apply classify s (lowLaw s) (Table.highRule s) f
  · rintro x l ⟨g,_,⟨_,d,_,m,o⟩|⟨_,_,t,_⟩⟩
    · exact m.2 0 (by omega) b
    have r : x≠c-2 := by intro z;subst x;omega
    have m : pop P (2*a-2) (2*a)=2*a-(2*a-2) := popfull (fun _ j t=>h _ (by omega) t)
    unfold H at t
    rw [Gap.add _ (j:=2*a-2) (by omega) (by omega)] at t;omega
  intro _ _ u
  obtain ⟨d,_,m,o,_⟩ := u.minOdd
  exact m.2 0 (by omega) b

structure Edge (a c : Nat) (P : Board) : Prop extends Frame a c P where
  zero : P a
  miss : ¬P (a+1)
  two : P (a+2)
  endpt : ∀ z, a+k a c+2≤z → z<2*a → P z
  c0 : P (2*a)
  last : P (3*a-1)
  only : ∀ z, P z → 2*a≤z → z=2*a ∨ z=3*a-1
  even : above a P%2=0
  low : U a P (c-2)%2=0
  blank : ¬P (a+(c-2))

theorem Edge.pairB (s : Size a c) (f : Edge a c P)
    (j : a+(c-2)<x) (h : x<2*a) (q : P x) : pair a c P a x := by
  have := s.width;have := s.offset
  let Q := duo a c P a x
  have u : above a Q+2=above a P := duoCount f.zero q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have e : ∀ z, Q z → z<2*a := by
    intro z p
    by_cases b : 2*a≤z
    · have := f.only _ p.1.1 b;have := p.1.2;have := p.2
      unfold D at *;omega
    omega
  have g : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have m : ∀ b, MinB a Q b → b%2=1 → False := by
    intro b r o
    by_cases k : b=1
    · subst b;exact f.miss r.1.1.1
    exact r.2 2 (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two)
  have := f.even
  apply both f.zero q (by omega) (by omega) (by omega)
  apply ((common s).hall.pure g e).mpr
  refine ⟨by omega,classify s (lowLaw s) (Table.highRule s) g ?_ ?_⟩
  · rintro _ _ ⟨_,_,⟨_,_,_,t,o⟩|⟨t,_⟩⟩
    · exact m _ t o
    have := e _ t;omega
  intro _ _ u
  obtain ⟨b,_,r,o,_⟩:=u.minOdd
  exact m b r o

theorem Edge.pairC (s : Size a c) (f : Edge a c P) : pair a c P (2*a) (3*a-1) := by
  have := s.width;have := s.offset
  let Q := duo a c P (2*a) (3*a-1)
  have g : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have e : ∀ z, Q z → z<2*a := by
    intro z p
    by_cases b : 2*a≤z
    · rcases f.only _ p.1.1 b with rfl|rfl
      · exact False.elim (p.1.2 (.inl rfl))
      exact False.elim (p.2 (.inl rfl))
    omega
  have b : above a Q=above a P :=
    popEq (fun _ j h=>duoSame (by omega) (by omega) (by omega) (by omega))
  exact both f.c0 f.last (by omega) (by omega) (by omega) (((common s).hall.pure g e).mpr
    ⟨by rw [b];exact f.even,free0 s (lowLaw s) (Table.highRule s) g
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero)
      (fun h=>h.1.2 (.inl rfl))⟩)

theorem Edge.works (s : Size a c) (f : Edge a c P) : Loss a c off P := by
  have := s.offset;have := s.width
  have ke : k a c=a+1-c := rfl
  apply recursion.mpr
  refine ⟨fun h=>h,?_⟩
  rintro ⟨x,p,h⟩
  by_cases l : x<a
  · exact freeB0 s f.toFrame f.zero f.endpt f.low x l ⟨p,h⟩
  by_cases k : 2*a≤x
  · rcases f.only _ p k with rfl|rfl
    · exact refute (f.pairC s).1 ⟨p,h⟩
    exact refute (f.pairC s).2 ⟨p,h⟩
  by_cases z : x=a
  · subst x
    exact refute (f.pairB s (x:=2*a-1) (by omega) (by omega) (f.endpt _ (by omega) (by omega))).1 ⟨p,h⟩
  by_cases j : a+(c-2)<x
  · exact refute (f.pairB s j (by omega) p).2 ⟨p,h⟩
  have e : x≠a+(c-2) := fun w=>f.blank (w ▸ p)
  have b : U a (cut a c P x) (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) (by omega) p
  have m := f.low
  have u : T a (cut a c P x) (c-2)=1 := popSingle (by omega) (by omega)
    (survives f.c0 (by omega) (by omega))
    (by intro y t r q;have := f.only _ q.1 t;omega)
  exact takeP s (f.toFrame.keep (by omega)) (by omega) (by omega)
    (survives f.c0 (by omega) (by omega))
    (survives (f.endpt _ (by omega) (by omega)) (by omega) (by omega)) h

#print axioms Edge.works

end
end NearPass.Apex
