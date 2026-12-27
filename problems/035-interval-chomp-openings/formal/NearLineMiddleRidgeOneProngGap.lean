import NearLineMiddleRidgeOneFork
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Prong.tag (s : Size a c) (u : Prong a c h P) (i : Nat)
    (l : i<c-3) (p : P (a+i)) (d : i=0 ∨ T a P i%2=1) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.hi
  have ke : k a c=a+1-c := rfl
  have n : U a P (c-3)+1=a+(c-3)-a := cutCount (x:=a+h) (by omega) (by omega)
    (fun _ b r=>u.low _ b (by omega))
  have q := (u.high (2*a-1) (by omega) (by omega)).mpr (by omega)
  have t : H a c P (c-3)=1:=popSingle (by omega) (by omega) q
    (by intro z b r p;have := (u.high _ (by omega) r).mp p;omega)
  exact LowC.hitLow s (lowLaw s) u.toFrame (by omega) (by omega) t q l p
    ((u.low _ (by omega) (by omega)).mpr (by omega)) ((u.tail _ (by omega)).mpr (by omega)) d

theorem Prong.gap (s : Size a c) (u : Prong a c h P) :
    ¬Loss a c off (cut a c P (a+(c-3))) := by
  have := s.width;have := s.offset;have := s.even;have := u.lo;have := u.hi;have := u.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+(c-3)) (2*a+3)
  have q := (u.low (a+(c-3)) (by omega) (by omega)).mpr (by omega)
  have n : above a Q=above a (cut a c P (a+(c-3))) := cPop (by omega) (by omega)
  have z : above a (cut a c P (a+(c-3)))+1=above a P :=
    dPop (by omega) (by omega) (by omega) q
  have := u.n
  have m : U a Q (c-2)=U a (cut a c P (a+(c-3))) (c-2) := cPop (by omega) (by omega)
  have y : U a (cut a c P (a+(c-3))) (c-2)+1=U a P (c-2) :=
    dPop (by omega) (by omega) (by omega) q
  have r : U a P (c-2)+1=a+(c-2)-a := cutCount (x:=a+h) (by omega) (by omega) u.low
  have t : T a Q a+1=T a (cut a c P (a+(c-3))) a :=dPop (by omega) (by omega) (by omega)
    (survives ((u.tail (2*a+3) (by omega)).mpr (by omega)) (by omega) (by omega))
  have f : T a (cut a c P (a+(c-3))) a=T a P a := by
    apply popEq;intro w l b;unfold cut;rw [u.tail _ l];unfold D;omega
  have := doubleCount u.tail (by omega) (by omega : 0<a)
  refine done (survives ((u.tail (2*a+3) (by omega)).mpr (by omega)) (by omega) (by omega))
    (Anchor.Pen.gapGood s (lowLaw s) (Table.highRule s) (common s).hall (P:=Q) (r:=1)
      ⟨⟨duoFrame u.toFrame (by omega) (by omega),?_,by omega,by omega,?_,?_⟩,
        rfl,by omega,by omega,by omega,?_,?_,fun p=>p.1.2 (.inl rfl),?_⟩)
  · intro z p;by_cases l : z<2*a
    · omega
    have := (u.tail _ (by omega)).mp p.1.1;omega
  · intro i l;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.tail _ (by omega)).mpr (by omega))
  · intro p;have := (u.tail _ (by omega)).mp p.1.1;omega
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.high _ (by omega) (by omega)).mpr (by omega))
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((u.high _ (by omega) (by omega)).mpr (by omega))
  intro i l _ _ g
  by_cases b : i=1
  · omega
  exact False.elim (g 1 (by omega) (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((u.low _ (by omega) (by omega)).mpr (by omega))))

#print axioms Prong.gap
end
end NearPass.Index
