import TinyEightLowLateLast
import TinyEightRoofSpecial
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {v a g y b i j k t m n z x u w p q r l :Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

theorem normalize (lo:31≤a) (o:a%2=1) (L:7≤k) (R:k≤12)
    (_M:0≤t) (mt:t≤1) :
    Little.code g v u (a-7-k-t) = Little.code g v u (24-k-t) := by
  unfold Little.code
  split
  · have same : Little.label u (Little.span u v+(a-7-k-t)) = Little.label u (Little.span u v+(24-k-t)) := by
      unfold Little.label;repeat' first | omega | split
    rw [same]
  have same : Little.page (a-7-k-t) = Little.page (24-k-t):=by
    unfold Little.page;repeat' first | omega | split
  rw [same]

namespace Scene
variable (s:Scene a g b y P z) (c:Roof.Basic a g)
include s c
theorem lone (h:b=4) :
    goodAt a 8 (Regular.mark a g) P (a+1) ↔ warm g b 1 (z%8192) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  have e:g=3:=by omega
  subst g
  have w:=Roof.special lo o c s.front
    (by intro x r;rw [s.floor _ (by omega)];omega)
    (by intro i l r;exact s.middle _ l (by omega))
    (by rw [s.floor _ (by omega)];omega) (fun x p=>by have:=s.cap x p;omega)
  have id:P (2*a) ↔ z%8192/32%2=1 := by
    have q:=s.chunk (i:=5) (j:=1) (by decide)
    rw [Jet.digits,Jet.digits,Nat.add_zero,show 2*a-5+5=2*a by omega] at q
    rcases digit P (2*a) with ⟨v0,x⟩|⟨v0,x⟩ <;>rw [v0] at q <;>simp [x] <;> omega
  rw [w,warm,ite_eq_left (by omega),decide_eq_true_eq,
    show 2*a-3=2*a-5+2 by omega,s.chunk (by decide),s.bit12,show 2*a+(y-1)=3*a-5 by omega,id]
  simp only [show 2^2=4 by decide,show 2^3=8 by decide]
  rw [show (¬ z%8192/32%2=1)=(z%8192/32%2=0) from propext (by omega)]

theorem ordinary (cand:j=1∨j=3∨j=5) (ne:¬(b=4 ∧ j=1)) :
    goodAt a 8 (Regular.mark a g) P (a+j) ↔ warm g b j (z%8192) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  let Q:=cut a 8 P (a+j)
  have fg:Front a 8 allPts 0 Q:=s.front.cutAt (Nat.zero_le _)
  have low:∀ x,x<a→Q x:=fun x h=>⟨s.toShape.full _ (by omega),by unfold D;omega⟩
  have cap:∀ x,Q x→x<2*a+5:=by
    intro x p
    have :=s.cap x p.1;have d:=p.2;unfold D at d
    omega
  let v:=z%8192/32%2^j
  have h:Jet.digits Q (2*a) 5=v:=by
    rw [Jet.digMask (P:=P) (i:=j) (by intro x l;unfold Q cut D;apply and_congr_right;intro _;omega),
      show 2*a=2*a-5+5 by omega,s.chunk (by decide)]
    unfold v
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega:j≤5))]
  let w:=Little.width v
  have lim:7≤w ∧ w≤12:=by
    have q:∀ k:Fin 32,7≤Little.width k.val ∧ Little.width k.val≤12:=by decide +kernel
    exact q ⟨v,h ▸ Jet.width _ _ _⟩
  have high:Jet.digits Q (2*a-7) 7=(if b=6 then 1 else 3)+4*(z%8192%32):=by
    rw [Jet.digEq (P:=P) (by intro i h;apply and_iff_left;unfold D;omega),
      show 7=2+5 by decide,River.joinDigits,s.upperBits,show 2*a-7+2=2*a-5+0 by omega,
      s.chunk (by decide)]
    omega
  have start:Jet.digits Q a w=2^w-1-2^j:=by
    rw [Jet.digDrop (P:=P) (i:=j) (by omega) (s.toShape.full _ (by omega))
      (by intro k l;unfold Q cut D;apply and_congr_right;intro _;omega),
      Jet.digFull (fun _ l=>s.toShape.full _ (by omega))]
  have mid:pop Q (a+w) (2*a-7)=a-7-w-(if 8≤b then 1 else 0):=by
    have see (x) (l:a+w≤x) (u:x<2*a-7):Q x ↔ x≠a+y:=by
      rw [show Q x ↔ P x ∧ ¬D a 8 (a+j) x from Iff.rfl,s.floor x (by omega)]
      apply and_iff_left;unfold D;omega
    split
    · have q:=popDrop (P:=fun _=>True) (Q:=Q) (by omega:a+w≤a+y) (by omega:a+y<2*a-7) trivial
        (by intro x l r;rw [see x l r,true_and])
      rw [popfull (P:=fun _=>True) (by simp)] at q
      omega
    rw [popfull (by intro x l r;rw [see x l r];omega)]
    omega
  rw [goodAt,and_iff_right (s.toShape.full _ (by omega)),c.read fg low cap]
  dsimp only
  rw [h,high,start,mid,Little.read,warm,ite_eq_right ne]
  rw [normalize lo o lim.1 lim.2 (by omega) (by split <;>omega)]

theorem warmEq (cand:j=1∨j=3∨j=5) :
    goodAt a 8 (Regular.mark a g) P (a+j) ↔ warm g b j (z%8192) := by
  by_cases e:b=4 ∧ j=1
  · rw [e.2];exact s.lone c e.1
  exact s.ordinary c cand e
end Scene
#print axioms Scene.warmEq

end
end Interval.Eight.Sunset

