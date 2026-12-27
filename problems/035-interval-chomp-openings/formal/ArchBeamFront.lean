import ArchBeamRead
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Beam
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem sectionAt (s : Size a c k n) (p : Deck a c k n P) (u : i≤k) :
    slot a P i=⟨lowAt a P i,true⟩ := by
  have :=s.sum;have :=s.offset
  unfold slot lowAt;rw [onB.mpr (p.haveAt (2*a+i) (by omega) (by omega))]

theorem pairAt (s : Size a c k n) (p : Deck a c k n P) (u : i≤n) :
    joint a k P i=⟨lowAt a P i,true,upperAt a k P i,true⟩ := by
  have :=s.sum;have :=s.offset;have :=s.wide
  unfold joint lowAt upperAt
  rw [onB.mpr (p.haveAt (2*a+i) (by omega) (by omega)),
    onB.mpr (p.haveAt (2*a+k+i) (by omega) (by omega))]

theorem front (s : Size a c k n) (o : n%2=1) (p : Deck a c k n P)
    (g : n+2*r≤k) (h : Holds rt0 (read a k P (n+2*r+1) t)) :
    ∃ z, outside n (slot a P) r t=beginAt z ∧ Holds rt0 (read a k P (n+1) z) := by
  induction r generalizing t with
  | zero => exact ⟨t,rfl,h⟩
  | succ r ih =>
    rw [show n+2*(r+1)+1=n+(0+2*r+2)+1 by omega] at h
    have u:=fold t1 s p (by omega) h (by intro;omega) (by simp;omega)
    have w:=fold t2 s p (i:=n+(0+2*r+1)) (by omega) u (by intro;omega) (by simp;omega)
    rw [outside,sectionAt s p (by omega),sectionAt s p (by omega)]
    apply ih (by omega)
    rw [show n+2*r+1=n+(0+2*r+1) by omega]
    exact w

theorem top (s : Size a c k n) (p : Deck a c k n P)
    (g : 3+2*m+4=n) (h : Holds rt0 (read a k P (n+1) t)) :
    Holds rt5 (read a k P (3+2*m+1) (header m (joint a k P) (beginAt t))) := by
  have :=s.wide;have :=s.sum;have :=s.offset
  rw [← g] at h
  have j:=fold t3 s p (by omega) h (by intro;omega) (by change _=0;omega)
  have u:=fold t4 s p (i:=3+2*m+3) (by omega) j (by simp) (by change _=1;omega)
  have v:=fold t5 s p (i:=3+2*m+2) (by omega) u (by simp) (by change _=0;omega)
  have w:=fold t6 s p (i:=3+2*m+1) (by omega) v (by simp) (by change _=1;omega)
  have e : upperAt a k P n=false:=offB.mpr fun b=>by have :=p.limit _ b;omega
  rw [header,pairAt s p (by omega),pairAt s p (by omega),pairAt s p (by omega),
    pairAt s p (by omega),g,e]
  rw [g] at w
  exact w
#print axioms front
#print axioms top
end Beam
end
end Current.Wide.Arch

