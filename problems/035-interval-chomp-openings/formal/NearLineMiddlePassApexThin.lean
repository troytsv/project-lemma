import NearLineMiddlePassApexStart
namespace NearPass.Apex
open Interval NearRim Band Hall Index
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Thin.oddB (s : Size a c) (f : Thin a c t P) : above a P%2=1 := by
  have := s.offset;have := s.width;have := s.odd;have := f.hi
  have u := f.count s (i:=a) (by omega) (by omega) (by omega)
  unfold U at u;rw [show a+a=2*a by omega] at u;unfold above;omega

theorem Thin.u (s : Size a c) (f : Thin a c t P) : U a P (c-2)%2=0 := by
  have := s.width;have := s.offset;have := s.even
  have h := f.count s (by omega) f.hi (by omega)
  omega

theorem Thin.twin (s : Size a c) (f : Thin a c t P) : TwinLow a c P := by
  have := s.width;have := s.offset;have := f.hi;have := f.lo
  have ke : k a c=a+1-c := rfl
  exact ⟨f.toFrame,f.hit (by omega) (by omega) (by omega) (by omega),
    f.hit (by omega) (by omega) (by omega) (by omega),
    fun _ j u=>f.hit (by omega) u (by omega) (by omega),f.c0,.inl (f.u s)⟩

theorem Thin.last (s : Size a c) (f : Thin a c t P) :
    Index.Quiet a c P (2*a-1) := by
  have := s.offset;have := s.width;have := f.hi
  have ke : k a c=a+1-c := rfl
  have y : P (2*a-1) := (f.twin s).endpt _ (by omega) (by omega)
  have b : above a (cut a c P (2*a-1))+1=above a P := dPop (by omega) (by omega) (by omega) y
  have := f.oddB s
  intro h
  exact (Table.origin s).even
    ⟨f.toFrame.keep (by omega),survives (f.twin s).zero (by omega) (by omega),
      fun p=>p.2 (.inl rfl),survives f.c0 (by omega) (by omega),
      fun _ p=>f.bound s _ p.1,fun _ p l=>by have := f.only _ p.1 l;omega⟩ (by omega) h.2

theorem Thin.low (s : Size a c) (f : Thin a c t P)
    (l : a<x) (u : x<a+(c-2)) : Index.Quiet a c P x := by
  have := s.offset;have := s.width
  have ke : k a c=a+1-c := rfl
  intro h
  have b : U a (cut a c P x) (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) u h.1
  have := f.u s
  have e : T a (cut a c P x) (c-2)=1 :=
    popSingle (by omega) (by omega) (survives f.c0 (by omega) (by omega)) (by
      intro z j r p;by_cases d : 2*a<z
      · have := f.only _ p.1 d;omega
      omega)
  exact takeP s (f.toFrame.keep (by omega)) (by omega) (by omega)
    (survives f.c0 (by omega) (by omega))
    (survives ((f.twin s).endpt _ (by omega) (by omega)) (by omega) (by omega)) h.2

theorem Thin.pen (s : Size a c) (f : Thin a c t P) (e : t≠c-3) :
    Index.Quiet a c P (2*a-2) := by
  have := s.offset;have := s.width;have := s.even;have := f.hi
  have ke : k a c=a+1-c := rfl
  let Q := cut a c P (2*a-2)
  have g : P (2*a-2) := (f.twin s).endpt _ (by omega) (by omega)
  have h : H a c Q (c-3)+1=H a c P (c-3) := dPop (by omega) (by omega) (by omega) g
  have v : H a c P (c-3)=2*a-(a+k a c+(c-3)) := popfull (fun _ j t=>(f.twin s).endpt _ (by omega) t)
  have d : U a Q (c-3)=U a P (c-3) := cPop (by omega) (by omega)
  have := f.count s (i:=c-3) (by omega) (by omega) (by omega)
  have p : Q (2*a) := survives f.c0 (by omega) (by omega)
  have w : T a Q (c-3)=1 :=
    popSingle (by omega) (by omega) p (by
      intro z j r p;by_cases d : 2*a<z
      · have := f.only _ p.1 d;omega
      omega)
  apply refute (y:=c-3)
  change goodAt a c off Q (c-3)
  exact (lowLaw s Q (f.toFrame.keep (by omega)) _ (by omega)).mpr
    ⟨by omega,by omega,.inr ⟨p,by omega,by omega,
      survives ((f.twin s).endpt _ (by omega) (by omega)) (by omega) (by omega)⟩⟩

theorem Thin.center (s : Size a c) (f : Thin a c t P) :
    Index.Quiet a c P (2*a) := by
  have := s.width;have := s.offset;have := f.hi
  have ke : k a c=a+1-c := rfl
  have p := f.hit (x:=a+(c-1)) (by omega) (by omega) (by omega) (by omega)
  let Q := duo a c P (2*a) (a+(c-1))
  have m : cut a c P (2*a) (a+(c-1)) := survives p (by omega) (by omega)
  have b : above a (cut a c P (2*a))=above a P := cPop (by omega) (by omega)
  have v : above a Q+1=above a (cut a c P (2*a)) := dPop (by omega) (by omega) (by omega) m
  have := f.oddB s
  refine refute (y:=a+(c-1)) ⟨m,((common s).hall.pure
    (duoFrame f.toFrame (by omega) (by omega)) ?_).mpr
    ⟨show above a Q%2=0 by omega,free0 s (lowLaw s) (Table.highRule s) (duoFrame f.toFrame (by omega) (by omega))
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.twin s).zero)
      (fun p=>p.1.2 (.inl rfl))⟩⟩
  intro z q
  by_cases j : 2*a<z
  · have := f.only _ q.1.1 j;have := q.2;unfold D at this;omega
  have : z≠2*a := fun e=>q.1.2 (.inl e.symm)
  omega

end
end NearPass.Apex
