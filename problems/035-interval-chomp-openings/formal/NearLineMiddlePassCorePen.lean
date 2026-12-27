import NearLineMiddlePassCoreLow
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem Core.pen (s : Size a c) (pr : Pen.Law a c) (f : Core a c i P)
    (u : l<c-3) (o : l%2=1) (n : ¬P (3*a-3))
    (e : k a c+l<i → i=a-4 → P (3*a+i-1)) :
    goodAt a c off (cut a c P (2*a+l)) (2*a-2) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := f.long s;have := f.hi;have := f.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+l) (2*a-2)
  have w : ∀ z, 2*a≤z → z<3*a → (Q z ↔ z<3*a-3 ∧ z≠2*a+i ∧ z≠2*a+l) := by
    intro z j h;unfold Q;rw [duoEq];unfold D
    by_cases k : z<3*a-3
    · rw [f.fullC _ j k];omega
    have : z=3*a-3 → ¬P z := fun t=>t.symm ▸ n
    exact ⟨fun p=>by have : z≠3*a-3 := fun h=>this h p.1;omega,by omega⟩
  have d : ∀ z, 3*a≤z → (Q z ↔ 3*a+k a c+l≤z ∧ z<3*a+i) := by
    intro z h;unfold Q;rw [duoEq];unfold D
    constructor
    · intro p;have := f.noD s p.1 h (by omega);omega
    intro p
    refine ⟨?_,by omega⟩
    by_cases k : i=a-4 ∧ z=3*a+i-1
    · exact k.2.symm ▸ e (by omega) k.1
    exact f.fullD _ (by omega) (by omega) (by omega)
  have b : Pen.Seed a c l Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,u,o,?_,?_⟩
    · intro t r;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
    intro t r;rw [w _ (by omega) (by omega)];omega
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  by_cases y : k a c+l<i
  · refine pr.active (P:=Q) (i:=i) ⟨b,by omega,f.hi,f.odd,?_,?_,fun _ p j=>(d _ j).mp p⟩
    · intro t l r;rw [w _ (by omega) (by omega)];omega
    rw [Gap.add _ (j:=3*a+k a c+l) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z v k p;have := (d _ v).mp p;omega),
      popfull (fun _ j h=>(d _ (by omega)).mpr ⟨j,h⟩)]
    omega
  refine pr.quiet (P:=Q) ⟨b,?_,fun _=>(w _ (by omega) (by omega)).mpr (by omega),
    fun _ => fun _=>(w _ (by omega) (by omega)).mpr (by omega),?_⟩
  · have h := cutCount (P:=Q) (l:=2*a+(c-3)) (r:=3*a-3) (x:=2*a+i) (by omega) (by omega)
      (by intro z j v;rw [w _ (by omega) (by omega)];omega)
    rw [Gap.add _ (j:=3*a-3) (by omega) (by omega),
      pop0 (l:=3*a-3) (by intro z j h p;have := (w _ (by omega) (by omega)).mp p;omega)]
    omega
  intro z p
  by_cases v : z<2*a
  · omega
  by_cases j : z<3*a
  · have := (w _ (by omega) j).mp p;omega
  have := (d _ (by omega)).mp p;omega
#print axioms Core.pen

end
end NearPass.Fold
