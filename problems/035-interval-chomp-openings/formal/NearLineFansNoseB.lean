import NearLineFansNose
import NearLineMiddleProtectedTwoSpec
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band Hall
namespace Nose

theorem roof (u : Nose a c P) (z : Nat) (q : P z) (s : Size a c) : z<3*a-2 := by
  by_cases e : 2*a≤z
  · exact ((u.face z e).mp q).1
  have :=s.width;have :=s.offset;omega

theorem left (u : Nose a c P) (s : Size a c) (z : Nat) (l : 2*a≤z) (r : z<2*a+(c-2)) :
    P z ↔ z≠2*a+1 := by
  have :=s.width;have :=s.offset;rw [u.face z l];omega

theorem even (u : Nose a c P) (s : Size a c) :
    pop P (2*a+(c-2)) (3*a-2)%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even
  have :=cutCount (x:=2*a+(2*c-3)) (P:=P) (l:=2*a+(c-2)) (r:=3*a-2)
    (by omega) (by omega) (fun z l r=>(u.face _ (by omega)).trans (by omega))
  omega

theorem lastB (u : Nose a c P) (s : Size a c) (tl : TwoRowsLaw a c) :
    ¬goodAt a c off P (2*a-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have kk:k a c=a+1-c:=rfl
  let Q:=duo a c P (2*a-1) (2*a)
  have face : ∀ z,2*a≤z → (Q z ↔ 2*a+2≤z ∧ z<3*a-2 ∧ z≠2*a+(2*c-3)) := by
    intro z l;unfold Q;rw [duoEq,u.face _ l];unfold D;omega
  have none : ∀ z,2*a≤z → z<2*a+2 → ¬Q z := by
    intro z l r;rw [face _ l];omega
  have far : ∀ z,2*a+k a c≤z → (Q z ↔ z<3*a-2) := by
    intro z l;rw [face _ (by omega)];omega
  refine stop (y:=2*a) ⟨⟨(u.face _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  apply (tl (P:=Q) ⟨duoFrame u.toFrame (by omega) (by omega),
    fun z h=>by have :=u.roof _ h.1.1 s;omega,
    ⟨⟨u.row _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,none _ (by omega) (by omega)⟩).mpr
  refine .inl ⟨?_,?_,fun b _ _=>⟨?_,?_⟩⟩
  · unfold above
    have :=cutCount (x:=2*a-1) (P:=Q) (l:=a) (r:=2*a) (by omega) (by omega)
      (fun z l r=>by unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row z l r)];omega)
    omega
  · unfold T
    have :=cutCount (x:=2*a+(2*c-3)) (P:=Q) (l:=2*a+2) (r:=3*a-2)
      (by omega) (by omega) (fun z l r=>(face _ (by omega)).trans (by omega))
    rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),pop0 none,
      Gap.add _ (j:=3*a-2) (by omega) (by omega),
      pop0 (l:=3*a-2) (by intro z l r;rw [far z (by omega)];omega)]
    omega
  · intro t d e o w
    unfold Two.V at w
    by_cases l:3*a-2≤2*a+k a c+t
    · rw [pop0 (by intro z i j;rw [far z (by omega)];omega)] at w;omega
    rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
      popfull (fun z i j=>(far z (by omega)).mpr j),
      pop0 (by intro z i j;rw [far z (by omega)];omega)] at w
    unfold T at o
    rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),pop0 none,
      popfull (fun z i j=>(face z (by omega)).mpr (by omega))] at o
    omega
  intro r
  have w:=r.2.1
  unfold F at w
  rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
    popfull (fun z i j=>(far z (by omega)).mpr j),
    pop0 (by intro z i j;rw [far z (by omega)];omega)] at w
  omega

end Nose

end
end NearPass.Fans
