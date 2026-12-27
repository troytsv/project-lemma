import NearLineMiddlePassShellWin
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Last (a c : Nat) (P : Board) : Prop where
  frame : Frame a c P
  base : P a
  low : pairs P (a+1) (a+(c-3))
  gap : ¬P (a+(c-3))
  endB : ∀ t, a+(c-2)≤t → t<2*a-1 → P t
  miss : ¬P (2*a-1)
  zero : P (2*a)
  top : P (3*a-2)
  one : pairs P (2*a+1) (2*a+(c-3))
  bound : ∀ t, P t → t<2*a+(c-3) ∨ t=3*a-2

theorem Last.evens (s : Size a c) (f : Last a c P) :
    above a P%2=1 ∧ pop P (2*a+1) (2*a+(c-3))%2=0 := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  refine ⟨?_,f.one.even (by omega)⟩
  have := f.low.even (by omega)
  have lo : pop P a (a+1)=1 := popSingle (by omega) (by omega) f.base (by intro t d u _;omega)
  have hi : pop P (a+(c-3)) (a+(c-2))=0 :=
    pop0 (by intro t d u p;exact f.gap ((show t=a+(c-3) by omega) ▸ p))
  have t : pop P (2*a-1) (2*a)=0 :=
    pop0 (by intro t d u p;exact f.miss ((show t=2*a-1 by omega) ▸ p))
  unfold above
  rw [Gap.add _ (j:=a+1) (by omega) (by omega),
    Gap.add _ (l:=a+1) (j:=a+(c-3)) (by omega) (by omega),
    Gap.add _ (l:=a+(c-3)) (j:=a+(c-2)) (by omega) (by omega),
    Gap.add _ (l:=a+(c-2)) (j:=2*a-1) (by omega) (by omega),popfull f.endB]
  omega

theorem Last.final (s : Size a c) (hl : HighLaw a c) (f : Last a c P) :
    pair a c P a (3*a-2) := by
  have := s.width;have := s.offset;have := s.even
  have d₁ : cut a c P a (3*a-2) := ⟨f.top,by unfold D;omega⟩
  have d₂ : cut a c P (3*a-2) a := survives f.base (by omega) (by omega)
  have eq : duo a c P a (3*a-2)=duo a c P (3*a-2) a := by
    funext z; apply propext; rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  suffices t : Loss a c off (duo a c P a (3*a-2)) from
    ⟨⟨d₁,t⟩,d₂,by rw [eq] at t;exact t⟩
  apply shellLaw s hl (y:=0)
  refine ⟨duoFrame f.frame (by omega) (by omega),by omega,rfl,fun t=>t.1.2 (.inl rfl),
    fun t=>f.miss t.1.1,?_,by intro z d u;omega,
    f.low.byEq (by omega) ?_,?_,by intro z d u;omega,?_⟩
  · intro z p
    have := f.bound _ p.1.1
    have := p.2;have := p.1.2
    unfold D at *;omega
  · intro z d u; exact duoSame (by omega) (by omega) (by omega) (by omega)
  · unfold k
    intro z d u e
    exact iff_of_true ⟨⟨f.endB _ (by omega) u,by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨f.endB _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have v := (f.evens s).1
  have d := dPop (a:=a) (c:=c) (r:=2*a) (by omega) (Nat.le_refl a) (by omega) f.base
  have e : above a (duo a c P a (3*a-2))=pop (cut a c P a) a (2*a) :=
    cPop (by omega) (by omega)
  unfold above at *
  omega

theorem Last.center (s : Size a c) (hall : HallLaw a c) (f : Last a c P)
    (l : a+(c-2)≤x) (u : x<2*a-1) : pair a c P x (2*a) := by
  have := s.width;have := s.offset
  have p := f.endB _ l u
  apply both p f.zero (by omega) (by omega) (by omega)
  obtain ⟨m,n⟩ := f.evens s
  have shape : ∀ z, duo a c P x (2*a) z → z<2*a+(c-3) := by
    intro z w;have := f.bound _ w.1.1;have := w.1.2;unfold D at this;omega
  refine hall.near (duoFrame f.frame (by omega) (by omega))
    (fun z p=>by have := shape z p;unfold k;omega)
    ⟨⟨f.base,by unfold D;omega⟩,by unfold D;omega⟩ (fun w=>w.2 (.inl rfl)) ?_ ?_
  · have d := dPop (a:=a) (c:=c) (r:=2*a) (by omega) (by omega : a≤x) (by omega) p
    have e : above a (duo a c P x (2*a))=pop (cut a c P x) a (2*a) :=
      cPop (by omega) (by omega)
    unfold above at *
    omega
  unfold T
  rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),
    Gap.add _ (l:=2*a+1) (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a) (r:=2*a+1) (by intro z i j q;apply q.2;unfold D;omega),
    pop0 (l:=2*a+(c-3)) (by intro z i j q;have := shape _ q;omega),
    popEq (Q:=P) (l:=2*a+1) (r:=2*a+(c-3)) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))]
  omega

end
end NearPass.Band
