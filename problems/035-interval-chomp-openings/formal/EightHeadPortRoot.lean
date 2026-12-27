import EightHeadPortVerify
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}

open Jet

abbrev Source (a:Nat) (P:Board):= Frozen a 8 (initial a) (a+9) (Next.track a) P

theorem low (s:Source a P) (p:x<a-8 ∨ a-1≤x) (t:x<a+9) : P x :=
  s.1.2.1 _ t p

theorem forced (lo:31≤a) (s:Source a P) (l:2*a-6≤x) (u:x≤2*a) : P x:=by
  apply s.2 _ (Or.inr (by omega))
  rintro ⟨i,b,e⟩
  unfold Next.track hole at b;omega

def top (a:Nat) (P:Board):=digits P (2*a+1) 7

theorem initialBits : ∀ h:Fin 128,∀ i:Fin 41,(initialWord h.val).testBit i.val ↔
    i.val<25 ∨ 26≤i.val ∧ i.val<33 ∨ 33≤i.val ∧ h.val.testBit (i.val-33) := by decide +kernel

theorem start (lo:31≤a) (o:a%2=1) (s:Source a P) (l:1≤i) (u:i≤8) :
    Seen a (cut a 8 P i) (strike (initialWord (top a P)) i) := by
  have action:act a i i:=by rw [act,ite_eq_right (by omega),slot,ite_eq_left (by omega)]
  have bits (j) (b:j<41): (initialWord (top a P)).testBit j ↔
    j<25 ∨ 26≤j ∧ j<33 ∨ 33≤j ∧ (top a P).testBit (j-33):=
    initialBits ⟨_,width P (2*a+1) 7⟩ ⟨j,b⟩
  constructor
  · intro j b
    rw [slotCut lo (by omega) action b,cut,bits _ (by omega)]
    apply and_congr_left;intro d
    by_cases m:j<25
    · exact iff_of_true (.inl m) (low s (by unfold slot;(repeat' split)<;>omega)
        (by unfold slot;(repeat' split)<;>omega))
    by_cases e:j=25
    · subst j;unfold D slot at d;(repeat' split at d)<;>omega
    by_cases k:j<33
    · exact iff_of_true (.inr (.inl ⟨by omega,k⟩)) (forced lo s (by unfold slot;(repeat' split)<;>omega)
        (by unfold slot;(repeat' split)<;>omega))
    rw [or_iff_right m,or_iff_right (by omega),and_iff_right (by omega),top,digBit _ _ (show j-33<7 by omega),
      show slot a j=2*a+1+(j-33) by unfold slot;(repeat' split)<;>omega]
  · rw [coreCut (by omega),ite_eq_right (by omega),bits 40 (by decide),
      popfull (by intro z b d;exact ⟨low s (.inl d) (by omega),by unfold D;omega⟩)]
    have e:=(Nat.testBit_lt_two_pow (width P (2*a+1) 7))
    rw [top,show 40-33=7 by decide,e]
    simp;omega
  rintro z ⟨p,d⟩
  exact ⟨s.1.1 z p,by unfold D at d;omega⟩

theorem quiet (lo:31≤a) (s:Source a P) : ¬trigger a P := by
  rw [trigger,digFull (by intro j l;exact low s (.inl (by omega)) (by omega)),
    digFull (by intro j l;exact low s (.inr (by omega)) (by omega))]
  decide +kernel

theorem litZero (lo:31≤a) (s:Source a P) : trigger a (cut a 8 P 0) := by
  have bl:=digDrop (P:=P) (Q:=cut a 8 P 0) (x:=0) (show 0<9 by decide)
    (low s (.inl (by omega)) (by omega)) (by intro j l;rw [cut];apply and_congr_right;intro;unfold D;omega)
  have bh:=digMask (P:=P) (Q:=cut a 8 P 0) (x:=a-1) (n:=10) (i:=1) (by
    intro j l;rw [cut];apply and_congr_right;intro;unfold D;omega)
  rw [trigger,bl,bh,digFull (by intro j l;exact low s (.inl (by omega)) (by omega)),
    digFull (by intro j l;exact low s (.inr (by omega)) (by omega))]
  decide +kernel

theorem litHigh (lo:31≤a) (s:Source a P) (l:a+2≤x) (u:x<a+9) : trigger a (cut a 8 P x) := by
  let i:=x-(a-1)
  have il:3≤i:=by unfold i;omega
  have iu:i<10:=by unfold i;omega
  have h:x=a-1+i:=by unfold i;omega
  have bh:=digDrop (P:=P) (Q:=cut a 8 P x) iu (x:=a-1)
    (low s (.inr (by omega)) (by omega)) (by intro j b;rw [cut];apply and_congr_right;intro;unfold D;omega)
  rw [trigger,bh,digFull (by intro j b;exact ⟨low s (.inl (by omega)) (by omega),by unfold D;omega⟩),
    digFull (by intro j b;exact low s (.inr (by omega)) (by omega))]
  exact (by decide +kernel : ∀ i:Fin 10,3≤i.val→fire (2^9-1) (2^10-1-2^i.val)=true) ⟨i,iu⟩ il

#print axioms start
#print axioms quiet
#print axioms litHigh
end
end Interval.Eight.Port

