import NearLineMiddleProtectedHingePlainSpec
import NearLineMiddleProtectedHingeSingle
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem prefixB (s : Size a c) (r0 : r%2=1) (rt : r<c-2)
    (row : ∀ i,i≤r → P (a+i)) (bp : pairs P (a+(r+1)) (a+(c-2))) :
    U a P (c-2)%2=0 := by
  have := s.even
  have := bp.even (by omega)
  unfold U
  rw [Gap.add _ (j:=a+(r+1)) (by omega) (by omega),popfull (r:=a+(r+1))
    (by intro z h v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h;exact row i (by omega))]
  omega

theorem prefixC (r0 : r%2=1) (cols : ∀ i,i<r → P (2*a+i)) (gap : ¬P (2*a+r))
    (cp : pairs P (2*a+(r+1)) (2*a+t)) (b : r<i) (j : i≤t) (e : i%2=0) :
    T a P i%2=1 := by
  have q := (cp.sub (j:=2*a+i) (Nat.le_refl _) (by omega) rfl).even (by omega)
  unfold T
  rw [Gap.add _ (j:=2*a+(r+1)) (by omega) (by omega),
    Gap.add _ (j:=2*a+r) (by omega) (by omega),
    pop0 (l:=2*a+r) (r:=2*a+(r+1)) (by intro z h v p;exact gap ((by omega : z=2*a+r) ▸ p)),
    popfull (r:=2*a+r) (by intro z h v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h;exact cols i (by omega))]
  omega

structure Light (a c r : Nat) (P : Board) extends Frame a c P where
  pos : 0<r
  le : r<c-2
  odd : r%2=1
  before : ∀ i,i<r → P (2*a+i)
  hole : ¬P (2*a+r)
  low : ∀ i,i≤r → P (a+i)
  last : P (2*a-1)
  prev : P (2*a-2)
  nb : above a P%2=1
  nc : T a P (c-2)%2=1
  nu : U a P (c-2)%2=0
  tail : pairs P (2*a+(c-2)) (2*a+k a c)
  bound : ∀ z,P z → z<2*a+k a c

theorem Light.noM (s : Size a c) (pl : ProtectedLaw a c) (u : Light a c r P)
    (b : ∀ z,P z → z<2*a+(c-2)) : Loss a c off P := by
  have := s.width;have := s.offset
  have ct : T a P a=T a P (c-2) := by
    unfold T;rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro z l _ v;have := b _ v;omega),Nat.add_zero]
  · refine pl.odd u.toFrame b u.pos (by have := u.le;omega) u.odd u.before u.hole
      (ct.symm ▸ u.nc) u.nb u.nu u.last u.prev ?_
    intro i l v p j
    have k := u.odd
    by_cases d : i=r
    · omega
    exact False.elim (j r (by omega) (by omega) (u.low r (by omega)))


end
end NearPass.Hinge
