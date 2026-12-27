import NearLineMiddlePassThirdEven
namespace NearPass.Index
open Interval NearRim Band Hall Apex
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Three.oddTail (s : Size a c) (f : Three a c P)
    (l : 4≤t) (h : t<a)
    (v : F a c (cut a c P (a+t))%2=1) :
    pair a c P (a+t) (2*a) := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+t) (2*a)
  have hit := f.hit (x:=a+t) (by omega) (by omega) (by omega)
  have q : Q (2*a+2) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two
  have e : ∀ z, Q z → 2*a≤z → z=2*a+2 ∨ 2*a+k a c+3≤z ∧ z<3*a := by
    intro z p j
    have : z≠2*a := fun u=>p.2 (.inl u.symm)
    have := f.fieldC _ j p.1.1;omega
  have g : ∀ i, 2<i → i≤k a c → T a Q i=1 :=
    fun _ j t=>popSingle (by omega) (by omega) q (by intro z r y p;have := e _ p r;omega)
  have u : F a c Q=F a c (cut a c P (a+t)) := cPop (by omega) (by omega)
  have d : above a (cut a c P (a+t))+1=above a P := dPop (by omega) (by omega) (by omega) hit
  have w : above a Q=above a (cut a c P (a+t)) := cPop (by omega) (by omega)
  have := f.bEven s
  apply both hit f.zero (by omega) (by omega) (by omega)
  apply (Table.double s (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),
    fun _ p=>f.bound s _ p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.twin s).zero,
    fun p=>p.2 (.inl rfl)⟩).mpr
  have e1 : Hall.L a c Q=1 := g (k a c) (by omega) (by omega)
  refine .inr ⟨by omega,by omega,by omega,?_,2,⟨⟨by omega,q⟩,?_⟩,rfl,?_⟩
  · intro j l h p
    by_cases d : 2<j
    · rw [g _ d h] at p;contradiction
    have b : F a c Q=Two.V a c Q j := by
      unfold F Two.V
      rw [Gap.add _ (j:=2*a+k a c+j) (by omega) (by omega),
        pop0 (l:=2*a+k a c) (by intro z i t p;have := e _ p (by omega);omega),Nat.zero_add]
    omega
  · intro i a;have := e _ a.2 (by omega);omega
  intro i r
  have := e _ r.2 (by omega);omega

theorem Three.center (s : Size a c) (f : Three a c P) : Index.Quiet a c P (2*a) := by
  have := s.width;have := s.offset
  have ke : k a c=a+1-c := rfl
  let Q := cut a c P (a+(c-2))
  have g : F a c Q=1 :=
    popSingle (by omega) (by omega) (show Q (3*a-1) from ⟨f.last,by unfold D;omega⟩)
      (by intro z j t p;have := p.2;unfold D at this;omega)
  exact refute (f.oddTail s (t:=c-2) (by omega) (by omega) (show F a c Q%2=1 by omega)).2

end
end NearPass.Index
