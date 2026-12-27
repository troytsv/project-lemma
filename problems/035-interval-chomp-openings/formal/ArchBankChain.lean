import ArchBankRead
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Bank
open Profile CapeRead Relay Cape
set_option maxHeartbeats 1800000
theorem front (s : Size a c k n) (p : Pier a c k n P)
    (g : n+2*r≤k) (h : signal a k P (n+2*r+1) t ∈ l0) :
    ∃ z, outside n (slot a P) r t=beginAt z ∧ signal a k P (n+1) z ∈ l0 := by
  induction r generalizing t with
  | zero => exact ⟨t,rfl,h⟩
  | succ r ih =>
    rw [show n+2*(r+1)+1=n+(0+2*r+2)+1 by omega] at h
    have u:=scan b1 s p (by omega) h (by intro;omega) (by simp)
    have w:=scan b2 s p (i:=n+(0+2*r+1)) (by omega) u (by intro;omega) (by simp)
    rw [outside,edge s p (by omega) (by omega),edge s p (by omega) (by omega)]
    apply ih (by omega)
    rw [show n+2*r+1=n+(0+2*r+1) by omega]
    exact w

theorem top (s : Size a c k n) (p : Pier a c k n P)
    (g : 3+2*m+4=n) (h : signal a k P (n+1) t ∈ l0) :
    signal a k P (3+2*m+1) (header m (joint a k P) (beginAt t)) ∈ l5 := by
  have :=s.wide
  rw [← g] at h
  have j:=scan b3 s p (by omega) h (by intro;omega) (by simp)
  have u:=scan b4 s p (i:=3+2*m+3) (by omega) j (by simp) (by simp)
  have v:=scan b5 s p (i:=3+2*m+2) (by omega) u (by simp) (by intro;omega)
  have w:=scan b6 s p (i:=3+2*m+1) (by omega) v (by simp) (by simp)
  have e:=last s p
  rw [header,g,e.1,jointFull s p (by omega),jointFull s p (by omega),jointFull s p (by omega)]
  rw [g] at w
  exact w

theorem finish (s : Size a c k n) (p : Pier a c k n P)
    (e : signal a k P 4 t ∈ l5) :
    doneAt (joint a k P 3) (joint a k P 2) (joint a k P 1) (tip a P) t =
      pop P (3*a) (4*a)%2 := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have j:=scan b9 s p (i:=3) (by omega) e (by simp) (by simp)
  have u:=scan b10 s p (i:=2) (by omega) j (by simp) (by simp)
  let z:=a10 (a9 t (lowAt a P 3) (upperAt a k P 3)) (lowAt a P 2) (upperAt a k P 2)
  have q:=fin (signal a k P 2 z) u (upperAt a k P 1)
  have b:tip a P=⟨true,true,false⟩ := by
    unfold tip;rw [onB.mpr (p.full _ (by omega) (by omega)),onB.mpr p.q0,
      offB.mpr (show ¬P (4*a) by intro v;have :=p.limit _ v;omega)]
  rw [jointFull s p (by omega),jointFull s p (by omega),jointFull s p (by omega),b,
    show lowAt a P 1=true from onB.mpr p.q1]
  change output (signal a k P 2 z) (upperAt a k P 1)=_
  rw [q]
  rw [popFront P (by omega : 3*a<4*a),bit1 p.q0,popFront P (by omega : 3*a+1<4*a),bit1 p.q1,
    show 3*a+1+1=3*a+2 by omega,Rim.popAdd P (by omega : 3*a+2≤3*a+k+1) (by omega : 3*a+k+1≤4*a),
    popFront P (by omega : 3*a+k+1<4*a),←inkNat,show 3*a+k+1+1=3*a+k+2 by omega]
  change (odd (pop P (3*a+2) (3*a+k+1)+pop P (3*a+k+2) (4*a)) ^^ ink P (3*a+k+1)).toNat=_
  rw [←bitParity,oddNat];omega

theorem mid (s : Size a c k n) (p : Pier a c k n P)
    (u : 3+2*m<n) (b : signal a k P (3+2*m+1) t ∈ l5) :
    inside (joint a k P) (tip a P) m t=pop P (3*a) (4*a)%2 := by
  have :=s.big;have :=s.wide
  induction m generalizing t with
  | zero => exact finish s p b
  | succ m ih =>
    rw [show 3+2*(m+1)+1=3+2*m+2+1 by omega] at b
    have j:=scan b7 s p (by omega) b (by simp) (by simp)
    have v:=scan b8 s p (i:=3+2*m+1) (by omega) j (by simp) (by simp)
    rw [inside,jointFull s p (by omega),jointFull s p (by omega)]
    exact ih (by omega) v

theorem count (s : Size a c k n) (p : Pier a c k n P)
    (f : n+(0+2*r)=k) (g : 3+2*m+4=n) :
    inside (joint a k P) (tip a P) m
      (header m (joint a k P) (outside n (slot a P) r 3))=pop P (3*a) (4*a)%2 := by
  have b:=head0 s P
  rw [show k+1=n+2*r+1 by omega] at b
  obtain ⟨z,v,w⟩:=front s p (by omega) b
  rw [v]
  exact mid s p (by omega) (top s p g w)

theorem Pier.loss (s : Size a c k n) (v : Portable a c k n) (p : Pier a c k n P)
    (b : pop P (3*a) (4*a)%2=1) : Loss a c off P :=
  v p.toReady (by intro i l;have :=p.limit _ l;omega) (fun _ _ f g=>(count s p f g).trans b)

#print axioms count
#print axioms Pier.loss
end Bank
end
end Current.Wide.Arch

