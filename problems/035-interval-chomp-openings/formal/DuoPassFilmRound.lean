import DuoPassFilmRoundA
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


theorem Base.keep (s : Bounds a c k m) (h : Base a c k m i P)
    (l : 5*a+2≤x) (b : x<5*a+i) (g : 5*a+2≤y) (d : y<5*a+i)
    (t : (x-5*a)%2=0 ∧ y=x+1 ∨ (y-5*a)%2=0 ∧ x=y+1) :
    Base a c k m i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu
  have z (r) (u:r≤5*a+1) (p:P r) : duo a c P x y r :=
    ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  exact ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>z _ (by omega) (h.f.haveAt _ l u)⟩,h.il,h.iu,h.ie,
      fun _ l u=>z _ (by omega) (h.head _ l u),fun p=>h.miss p.1.1,z _ (by omega) h.mid,
      fun _ l u=>z _ (by omega) (h.fills _ l u),z _ (by omega) h.b,
      h.twins.keep x y c l b g d (by omega) t,fun _ p=>h.cap _ p.1.1⟩

theorem Round.loss (s : Bounds a c k m) (d : GapLaw a c k m) (h : Round a c k m i P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t : count P (6*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
  have :=h.iu
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  have z:=h.top x p
  by_cases u:x<4*a-1
  · exact h.below s d u ⟨p,r⟩
  by_cases u:x=4*a-1
  · subst x;exact h.lastH s h.sweep ⟨p,r⟩
  by_cases b:x=5*a
  · subst x;exact h.b0 p
  by_cases b:x=5*a+1
  · subst x;exact h.baseB s d ⟨p,r⟩
  by_cases m:5*a+2≤x
  · obtain ⟨y,l,u,q,b⟩:=h.twins.mate m z p h.ie
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl))
      (6*a) (by omega)
    refine (Interval.recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (t ▸ dec)
      ⟨h.keep s m z l u b,h.lt,fun _ p=>h.top _ p.1.1,fun p=>h.b0 p.1.1,?_,?_⟩ rfl⟩
    · rw [popEq (Q:=P) (by intro z a b;exact ⟨fun t=>t.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
      exact h.parity
    rw [popEq (Q:=P) (by intro z a b;exact ⟨fun t=>t.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact h.sweep
  have w:=h.lt
  have pv:=h.pivot s w h.parity h.top
  by_cases v:x=4*a
  · subst x;exact pv.reject ⟨p,r⟩
  by_cases v:x=4*a+2
  · subst x;exact (pv.flip (by unfold D;omega)).reject ⟨p,r⟩
  have aux (y) (b:4*a+3≤y) (u:y<5*a) (q:P y) := h.toBase.one s w b u q
    (by intro z p l;have :=h.top z p;omega)
    (by rw [grow _ (by omega),bit0 h.b0,Nat.add_zero];exact h.parity)
  by_cases v:x=4*a+1
  · subst x
    exact ((aux (4*a+3) (by omega) (by omega) (h.head _ (by omega) (by omega))).flip
      (by unfold D;omega)).reject ⟨p,r⟩
  exact (aux _ (by omega) (by omega) p).reject ⟨p,r⟩
#print axioms Round.loss
end
end Screen.DuoPass.Film
