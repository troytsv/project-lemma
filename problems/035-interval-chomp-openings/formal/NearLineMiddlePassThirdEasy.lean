import NearLineMiddlePassApexEdge
namespace NearPass.Index
open Interval NearRim Band Hall Apex
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Three.hit (f : Three a c P) (l : a≤x) (h : x<2*a)
    (u : x≠a+3) : P x := (f.row _ l h).mpr u

theorem Three.bound (s : Size a c) (f : Three a c P) (z : Nat) (p : P z) : z<3*a := by
  have := s.offset;have := s.width
  by_cases j : 2*a≤z
  · have := f.fieldC _ j p;omega
  omega

theorem Three.bEven (s : Size a c) (f : Three a c P) : above a P%2=0 := by
  have := s.offset;have := s.width;have := s.odd
  have := cutCount (by omega) (by omega) f.row
  unfold above;omega

theorem Three.uOdd (s : Size a c) (f : Three a c P) : U a P (c-2)%2=1 := by
  have := s.offset;have := s.width;have := s.even
  have := cutCount (P:=P) (l:=a) (r:=a+(c-2)) (x:=a+3) (by omega) (by omega)
    (fun _ j t=>f.row _ j (by omega))
  unfold U;omega

theorem Three.twin (s : Size a c) (f : Three a c P) : TwinLow a c P := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  refine ⟨f.toFrame,f.hit (by omega) (by omega) (by omega),f.hit (by omega) (by omega) (by omega),
    fun _ j t=>f.hit (by omega) t (by omega),f.zero,.inr ?_⟩
  unfold T
  rw [Gap.add _ (j:=2*a+1) (by omega) (by omega),
    popSingle (l:=2*a) (r:=2*a+1) (by omega) (by omega) f.zero (by intro z j t;omega),
    popSingle (l:=2*a+1) (by omega) (by omega) f.two (by intro z j t p;have := f.fieldC _ (by omega) p;omega)]

theorem Three.toEdge (s : Size a c) (f : Three a c P) :
    Index.Quiet a c P (a+1) := by
  have := s.width;have := s.offset;have := s.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+1) (a+(c-2))
  have p : P (a+1) := (f.twin s).first
  have q : P (a+(c-2)) := f.hit (by omega) (by omega) (by omega)
  have u : above a Q+2=above a P := duoCount p q (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) c
  have w : U a Q (c-2)+1=U a P (c-2) := by
    unfold U Q duo
    rw [cPop (by omega) (by omega)]
    exact dPop (by omega) (by omega) (by omega) p
  have := f.uOdd s;have := f.bEven s
  refine refute (y:=a+(c-2)) ⟨survives q (by omega) (by omega), Edge.works s (P:=Q) ?_⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.twin s).zero,
    fun p=>p.1.2 (.inl rfl),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.hit (by omega) (by omega) (by omega)),
    fun z j t=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.hit (by omega) t (by omega)),
    ⟨⟨f.zero,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨f.last,by unfold D;omega⟩,by unfold D;omega⟩,
    ?_,by omega,by omega,fun q=>q.2 (.inl rfl)⟩
  intro z p j;have := f.fieldC _ j p.1.1;have := p.1.2;have := p.2;unfold D at *;omega

theorem Three.dropTwo (s : Size a c) (f : Three a c P) :
    Index.Quiet a c P (2*a+2) := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  let Q := cut a c P (2*a+2)
  have t : U a Q (c-2)=U a P (c-2) := cPop (by omega) (by omega)
  have w : Q (2*a) := survives f.zero (by omega) (by omega)
  have h : T a Q (c-2)=1 :=
    popSingle (by omega) (by omega) w (by
      intro z j t p;have := f.fieldC _ j p.1
      have : z≠2*a+2 := fun e=>p.2 (.inl e.symm)
      omega)
  intro d
  exact takeP s (P:=Q) (f.toFrame.keep (by omega)) (by rw [t];exact f.uOdd s) (by omega) w
    (survives (f.hit (by omega) (by omega) (by omega)) (by omega) (by omega)) d.2


end
end NearPass.Index
