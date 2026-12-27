import ArchBeamFront
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Beam
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem finish (s : Size a c k n) (p : Deck a c k n P)
    (e : Holds rt5 (read a k P 4 t)) :
    doneAt (joint a k P 3) (joint a k P 2) (joint a k P 1) (tip a P) t =
      (pop P (3*a) (4*a)+1)%2 := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have j:=fold t9 s p (i:=3) (by omega) e (by simp) (by decide)
  have u:=fold t10 s p (i:=2) (by omega) j (by simp) (by decide)
  let z:=a10 (a9 t (lowAt a P 3) (upperAt a k P 3)) (lowAt a P 2) (upperAt a k P 2)
  obtain ⟨i,l,r,v,w,a₁⟩:=p.first
  have y : light a k P 2=true:=lightOn.mpr ⟨i,l,r,v,w,fun t b=>a₁ t (by omega)⟩
  have q:=endAt (read a k P 2 z) u y (upperAt a k P 1)
  have b:tip a P=⟨true,true,false⟩ := by
    unfold tip;rw [onB.mpr (p.haveAt (2*a) (by omega) (by omega)),onB.mpr p.q0,
      offB.mpr (show ¬P (4*a) by intro g;have :=p.limit _ g;omega)]
  have u₁:¬P (3*a+1):=a₁ 1 (by omega) (by omega)
  rw [pairAt s p (by omega),pairAt s p (by omega),pairAt s p (by omega),b,
    show lowAt a P 1=false from offB.mpr u₁]
  change last (read a k P 2 z) (upperAt a k P 1)=_
  rw [q]
  rw [popFront P (by omega : 3*a<4*a),bit1 p.q0,popFront P (by omega : 3*a+1<4*a),bit0 u₁,
    show 3*a+1+1=3*a+2 by omega,Rim.popAdd P (by omega : 3*a+2≤3*a+k+1) (by omega : 3*a+k+1≤4*a),
    popFront P (by omega : 3*a+k+1<4*a),←inkNat,show 3*a+k+1+1=3*a+k+2 by omega]
  change (odd (pop P (3*a+2) (3*a+k+1)+pop P (3*a+k+2) (4*a)) ^^ ink P (3*a+k+1)).toNat=_
  rw [←bitParity,oddNat];omega

theorem mid (s : Size a c k n) (p : Deck a c k n P)
    (u : 3+2*m<n) (b : Holds rt5 (read a k P (3+2*m+1) t)) :
    inside (joint a k P) (tip a P) m t=(pop P (3*a) (4*a)+1)%2 := by
  have :=s.big;have :=s.wide
  induction m generalizing t with
  | zero => exact finish s p b
  | succ m ih =>
    rw [show 3+2*(m+1)+1=3+2*m+2+1 by omega] at b
    have j:=fold t7 s p (by omega) b (by simp) (by change _=0;omega)
    have v:=fold t8 s p (i:=3+2*m+1) (by omega) j (by simp) (by change _=1;omega)
    rw [inside,pairAt s p (by omega),pairAt s p (by omega)]
    exact ih (by omega) v

theorem count (s : Size a c k n) (p : Deck a c k n P)
    (f : n+(0+2*r)=k) (g : 3+2*m+4=n) :
    inside (joint a k P) (tip a P) m
      (header m (joint a k P) (outside n (slot a P) r 3))=(pop P (3*a) (4*a)+1)%2 := by
  have b:=seed0 s P
  rw [show k+1=n+2*r+1 by omega] at b
  obtain ⟨z,v,w⟩:=front s (by omega) p (by omega) b
  rw [v]
  exact mid s p (by omega) (top s p g w)
theorem Deck.loss (s : Size a c k n) (v : Portable a c k n) (p : Deck a c k n P)
    (b : pop P (3*a) (4*a)%2=0) : Loss a c off P :=
  v p.toReady (by intro i l;have :=p.limit _ l;omega)
    (by intro r m f g;rw [count s p f g];omega)
#print axioms count
#print axioms Deck.loss
end Beam
end
end Current.Wide.Arch

