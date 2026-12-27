import NearLineMiddleRidgeOneReturn
import NearLineMiddleRidgeOneFront
import NearLineMiddleCanopyOneLow
import NearLineMiddleCanopyOnePen
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem centerReady (s : Size a c) : Anchor.Gap.CenterLaw a c :=
  Anchor.Gap.center s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.prot s) (Table.double s) (Table.origin s)

theorem Ridge.loss (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (gh : Handles a c) (cl : Canopies a c) (u : Ridge a c h P) : Loss a c off P := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  refine Anchor.solve (Ridges a c) ?_ ⟨h,u⟩
  rintro Q ⟨t,v⟩
  have := v.lo;have := v.hi
  refine ⟨?_,v.free s,?_⟩
  · intro z p;by_cases l : z<3*a
    · omega
    have := v.high _ p (by omega);omega
  intro z l p
  by_cases r : z<2*a
  · apply Or.inl
    by_cases b : z=2*a-1
    · subst z;exact fun g=>v.last s ⟨p,g⟩
    by_cases d : z=2*a-2
    · subst z
      have w:=v.pen s v.no (v.parity s) (v.guard s) v.start (by omega) (by omega)
      exact fun g=>(recursion.mp g).2 ⟨_,w.2⟩
    by_cases j : z<a+(c-2)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
      by_cases o : i=0 ∨ i=1 ∨ i%2=0
      · exact fun g=>v.small s (by omega) o ⟨p,g⟩
      exact fun g=>v.lowB s sw v.no (by omega) (by omega) (by omega) ⟨p,g⟩
    exact fun g=>v.highB s (by omega) (by omega) ⟨p,g⟩
  by_cases b : z<2*a+(c-3)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    exact .inl (fun g=>v.short s (centerReady s) gh (by omega) p ⟨p,g⟩)
  by_cases d : z≤2*a+k a c+1
  · have w:=v.pen s v.no (v.parity s) (v.guard s) p (by omega) d
    exact .inl (fun g=>(recursion.mp g).2 ⟨_,w.1⟩)
  by_cases j : z<3*a-2
  · exact v.move s p (by omega) j
  by_cases g : 3*a≤z
  · exact .inl (fun h=>(recursion.mp h).2 ⟨_,(v.exit s cl g p).2⟩)
  have ne : z≠3*a-1:=fun e=>v.no (e ▸ p)
  have e : z=3*a-2:=by omega
  subst z
  have p' := (v.rest (3*a+k a c+1) (by omega)).mpr (by omega)
  exact .inl (fun h=>(recursion.mp h).2 ⟨_,(v.exit s cl (by omega) p').1⟩)

#print axioms Ridge.loss
end
end NearPass.Index
