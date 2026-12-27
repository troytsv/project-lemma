import LastReefPlay
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem four (e:Edge a c m) : RLaw a c m := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  intro P r u f low full pin start
  let x:=2*m-2+r
  have l:2*m-2≤x:=by unfold x;omega
  have d:x<2*m+2:=by unfold x;omega
  have op:=full _ l d
  let Q:=cut a c P x
  have shape (z) (h:Q z) : z<6*m-2+r ∨ 9*m-2+r≤z ∧ z<10*m-2+r := by
    have :=h.2;unfold D x at this;omega
  have rest:Rest a c m Q :=
    ⟨f.cutAt (by omega),fun _ _=>⟨low _ (by omega),by unfold D;omega⟩,
      ⟨pin,by unfold D;omega⟩,fun z v=>by have :=shape _ v;omega⟩
  have count:countR m Q=3:=by
    have drop:=popDrop (Q:=Q) l d op (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
    unfold countR;rw [popfull full] at drop;omega
  have first:∃ j, First a m j Q ∧ safe j:=by
    by_cases z:P a
    · exact ⟨0,⟨by omega,⟨z,by unfold D;omega⟩,by intros;omega⟩,.inl rfl⟩
    exact ⟨1,⟨by omega,⟨start.resolve_left z,by unfold D;omega⟩,by
      intro i v h;rw [show i=0 by omega] at h;exact z h.1⟩,.inr rfl⟩
  obtain ⟨j,v,o⟩:=first
  have beq:countB a m Q=pop P a (6*m-2+r):=by
    unfold countB
    rw [Gap.add _ (j:=6*m-2+r) (by omega) (by omega),
        pop0 (l:=6*m-2+r) (by intro z l u h;have :=shape _ h;omega),Nat.add_zero]
    exact popEq fun _ _ _=>and_iff_left (by unfold D x;omega)
  have teq:countT m Q=pop P (9*m-2+r) (10*m-2+r):=by
    unfold countT
    rw [Gap.add _ (j:=9*m-2+r) (by omega) (by omega),
      pop0 (r:=9*m-2+r) (by intro z l u h;have :=shape _ h;omega),Nat.zero_add,
      Gap.add _ (j:=10*m-2+r) (by omega) (by omega),
      pop0 (l:=10*m-2+r) (by intro z l u h;have :=shape _ h;omega),Nat.add_zero]
    exact popEq fun _ _ _=>and_iff_left (by unfold D x;omega)
  rw [goodAt,and_iff_right op,←beq,←teq];exact rest.value e count v o

#print axioms four
end
end EvenG.LastFront.Reef
