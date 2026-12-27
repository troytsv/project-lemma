import NearLineMiddleSwitchC
import NearLineMiddleProtectedTwoSpec
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem Third.zeroAfter (s : Size a c) (tl : TwoRowsLaw a c) {h1 : Nat} (h : Third a c h1 y r P)
    (p : P (a+i)) (l : c-2≤i) (d : i<a) (e : T a (cut a c P (a+i)) a%2=1) :
    goodAt a c off (cut a c P (a+i)) (2*a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top;have :=h.before;have :=h.pos;have :=h.span
  let Q:=duo a c P (a+i) (2*a)
  let R:=cut a c P (a+i)
  have v : R (2*a) := survives ((h.lowC 0 (by omega)).mpr (by omega)) (by omega) (by omega)
  have b : Rows a c Q := by
    refine ⟨duoFrame h.toFrame (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.prefixB 0 (by omega)),
      fun p =>p.2 (.inl rfl)⟩
    intro z p;have :=h.roof _ p.1.1;have :=p.2;unfold D at this;omega
  have eb : above a Q%2=0 := by
    have v : above a R+1=above a P :=dPop (by omega) (by omega) (by omega) p
    have g : above a Q=above a R := cPop (by omega) (by omega)
    have :=(h.harness s).total s;omega
  have ec : T a Q a%2=0 := by
    have y : T a Q a+1=T a R a := dPop (by omega) (by omega) (by omega) v
    change T a R a%2=1 at e;omega
  
  refine ⟨v,show Loss a c off Q from ?_⟩

  apply (tl b).mpr
  refine .inl ⟨eb,ec,?_⟩
  intro t u o
  have z := (h.lowC _ u.mem.1).mp u.mem.2.1.1
  by_cases j : 1<r
  · have lt := u.least 1 ⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((h.lowC _ (by omega)).mpr j)⟩
    have := u.mem.2.2
    unfold D at this;omega
  have := u.mem.2.2;unfold D at this;omega

#print axioms Third.zeroAfter
end
end NearPass.Switch
