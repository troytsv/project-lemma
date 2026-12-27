import EightQuietVDigits
import EightQuietVBits
import TinyEightLowV
import EightHeadRiver
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem State.zeroAfter (b:State a v u e n P) (eq:Jet.digits (cut a 8 P y) (2*a) 5=0) :
    cut a 8 P y=cut a 8 (clip a P) y := by
  funext z;apply propext
  constructor
  · intro p
    refine ⟨⟨p.1,?_⟩,p.2⟩
    have t:=b.cap _ p.1
    by_cases h:z<2*a
    · exact h
    have d:=(Jet.digBit (cut a 8 P y) (2*a) (by omega:z-2*a<5)).mpr
      (by rwa [show 2*a+(z-2*a)=z by omega])
    rw [eq,Nat.zero_testBit] at d;contradiction
  exact fun x=>⟨x.1.1,x.2⟩

theorem State.firstAt (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4) (hy:y<7) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔ first g y v u n := by
  have lo:=b.lo
  have d: Jet.digits (cut a 8 P y) (2*a) 5=v%2^y:=by
    rw [b.veq];apply Jet.digMask;intro i k;rw [cut];apply and_congr_right;intro _;unfold D;omega
  by_cases q:v%2^y=0
  · rw [b.zeroAfter (d.trans q),←b.row.start lo o hg (by omega),plain b.nsize (by omega) q]
  have t:Jet.digits (cut a 8 P y) 0 12=4095-2^y:=by
    rw [Jet.digDrop (P:=P) (i:=y) (by omega) (b.full _ (by omega)) ?_,
      Jet.digFull (fun j h=>b.full _ (by omega))]
    intro j h;rw [cut];apply and_congr_right;intro _;unfold D;omega
  have k:=b.limits
  have r:Jet.digits (cut a 8 P y) a 6=u%2^y:=by
    rw [Jet.digMask (P:=P) (i:=y) (by
      intro j z;rw [cut];apply and_congr_right;intro _;unfold D;omega),
      trunc (by omega) b.ueq,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]
  have f:Jet.digits (cut a 8 P y) (2*a-7) 7=n/2^y*2^y:=by
    rw [Jet.digEq (P:=cut a 8 (clip a P) y) (by
      intro j l;rw [cut,cut,clip,and_iff_left (show 2*a-7+j<2*a by omega)]),←b.row.lowHigh lo (by omega)]
    unfold Tower.hiKey address
    rw [Nat.mul_add_div (by decide),Nat.div_eq_of_lt (show 2^7*(u%64)+127<2^13 by omega),Nat.add_zero]
  have cap:∀z,cut a 8 P y z→z<a+6 ∨ 2*a-7≤z ∧ z<2*a+5:=by
    rintro z ⟨p,h⟩;have:=b.cap _ p;unfold D at h;omega
  rw [Rock.V.loss lo o hg (b.front.cutAt (Nat.zero_le _)) cap
    ⟨y,by omega,fun h=>h.2 (.inl rfl)⟩ (by omega),d,t,r,f,first,ite_eq_right q]
  rfl

theorem State.secondAt (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4)
    (l:7≤y) (h:y<width v) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔ second g y v u := by
  have k:=b.limits
  have p:0<v:=by
    by_cases s:v=0
    · rw [s] at h;change y<7 at h;omega
    omega
  have r:=b.top p
  unfold width at *
  have t:∃ i,y-7≤i ∧ i<5 ∧ P (2*a+i):=⟨_,by omega,by omega,r.2⟩
  rw [River.early b.lo o hg b.front b.cap b.full l (by omega) t,
      trunc (by unfold width;omega) b.ueq,show 12-y=5-(y-7) by omega,
      shift (by omega) b.veq]
  rfl

end
end Interval.Eight.Little
