import NearLineMiddleSwitchCanEven
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor Two
variable {R : Board} {p u e : Nat}
set_option maxHeartbeats 1800000
theorem CanRail.returnC (s : Size a c) (u : CanRail a c l h P)
    (b : 2*a+k a c+l<i) (r : i+1<3*a-5) (p : P i) (q : P (i+1)) (e : i%2=0) :
    CanRail a c l (min h (i-(2*a+k a c))) (duo a c P i (i+1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  let Q:=duo a c P i (i+1)
  have blk : pairs P (2*a+k a c) (3*a-5) := by
    intro z j t w
    by_cases g:z<2*a+k a c+h
    · exact iff_of_true (u.head _ j g) (u.head _ (by omega) (by omega))
    exact u.rest _ (by omega) t (by omega)
  have g : pairs Q (2*a+k a c) (3*a-5) := blk.drop (by omega)
    (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega)
  refine ⟨u.onC s p q (by omega) (by omega) (by omega) (by omega) (by omega),by omega,
    by omega,by omega,?_,g.sub (by omega) (by omega) (by omega),(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,(duoSame (by omega) (by omega) (by omega) (by omega)).trans (u.special.trans (duoSame (by omega) (by omega) (by omega) (by omega)).symm),?_⟩
  · intro z j t
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.head _ j (by omega))
  intro z j
  rw [duoEq,u.upper _ j];unfold D;omega


theorem CanRail.turn (s : Size a c) (u : CanRail a c l h P)
    (p : P (3*a-5)) (q : P (3*a-3)) :
    CanRail a c l h (duo a c P (3*a-5) (3*a-3)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  refine ⟨u.onC s p q (by omega) (by omega) (by omega) (by omega) (by omega),
    u.near,u.top,u.even,fun z l v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.head _ l v),
    u.rest.byEq (by omega) (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega))),(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,
    iff_of_false (fun h=>h.1.2 (.inl rfl)) (fun h=>h.2 (.inl rfl)),?_⟩
  intro z j;rw [duoEq,u.upper _ j]; unfold D;omega

theorem CanRail.lowPair (s : Size a c) (u : CanRail a c l h P)
    (b : 3*a≤i) (r : i+1<3*a+(l-1)) (p : P i) (q : P (i+1))
    (o : i%2=(3*a)%2) : CanRail a c l h (duo a c P i (i+1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  refine ⟨u.keepTwo s p q (by omega) (.inr ⟨by omega,by omega⟩) (u.strip.drop (by omega)
        (fun _ _ _=>duoBefore (by omega) (by omega)) o),u.near,u.top,u.even,
    fun z l v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.head _ l v),u.rest.byEq (by omega) (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega))),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,(duoSame (by omega) (by omega) (by omega) (by omega)).trans (u.special.trans (duoSame (by omega) (by omega) (by omega) (by omega)).symm),?_⟩
  intro z j;rw [duoEq,u.upper _ j];unfold D;omega

#print axioms CanRail.returnC
#print axioms CanRail.lowPair
end
end NearPass.Index
