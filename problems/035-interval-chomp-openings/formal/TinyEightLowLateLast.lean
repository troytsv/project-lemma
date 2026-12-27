import TinyEightLowLateFront
import EightQuietLastAdvance
import EightHeadRiverWord
import TinyEightTower
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000


namespace Scene
variable (s:Scene a g b y P z)
include s

theorem upperBits : Jet.digits P (2*a-7) 2=if b=6 then 1 else 3 := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  have a0:P (2*a-7):=(s.floor _ (by omega)).mpr (by omega)
  simp only [Jet.digits,Nat.add_zero,bit1 a0]
  split
  · rw [bit0 (by rw [s.floor _ (by omega)];omega)]
  rw [bit1 ((s.floor _ (by omega)).mpr (by omega))]

theorem right (e:b=6) : Last.right a P=3 ↔ P (2*a+(y-1)) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  have x:P (3*a-8):=s.toShape.middlePt (by omega) (by omega)
  have v (j) (l:2≤j) (r:j<7):bit P (3*a-8+j)=0 :=
    bit0 (fun p=>by have:=s.cap _ p;omega)
  rw [Last.right]
  simp only [Jet.digits,Nat.add_zero,bit1 x,v 2 (by decide) (by decide),
    v 3 (by decide) (by decide),
    v 4 (by decide) (by decide),
    v 5 (by decide) (by decide),
    v 6 (by decide) (by decide)]
  rw [show 3*a-8+1=2*a+(y-1) by omega]
  rcases digit P (2*a+(y-1)) with ⟨q,p⟩|⟨q,p⟩ <;>simp [q,p]

theorem lastLow (e:b<8) :
    goodAt a 8 (Regular.mark a g) P (a-1) ↔ finalT g b (z%8192) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  have rock:Last.RockPass a g:=fun h c l p n v w k=>Rock.loss lo o hg h c l p n v w k
  rw [Last.advanced lo o hg rock s.front (by omega:y=a-4 ∧ g=3 ∨ y=a-6)
    s.floor s.middle s.last s.toShape.gone,finalT,ite_eq_left e]
  dsimp only
  rw [decide_eq_true_eq,s.bit12]
  apply and_congr_right
  intro r
  have u:Last.left a P=1+4*(z%8192%16):=by
    rw [Last.left,show 6=2+4 by decide,River.joinDigits,s.upperBits,ite_eq_left (by omega),
      show 2*a-7+2=2*a-5+0 by omega,s.chunk (by decide)]
    omega
  rw [u,s.right (by omega)]

theorem lastHigh (e:8≤b) :
    goodAt a 8 (Regular.mark a g) P (a-1) ↔ finalT g b (z%8192) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  let Q:=cut a 8 P (a-1)
  have full:∀ i,i<a-7 → Q i:=fun i u=>⟨s.toShape.full _ (by omega),by unfold D;omega⟩
  have cap:∀ i,Q i → i<2*a:=by
    intro i p
    have:=s.cap _ p.1
    have d:=p.2;unfold D at d;omega
  have row:=Tower.rowRead lo (s.front.cutAt (by omega:0≤a-1)) full cap
  have shape:Tower.Shape a Q 6:=by
    refine ⟨a+6,.inr ⟨by omega,by omega,⟨s.toShape.full _ (by omega),by unfold D;omega⟩,by intros;omega⟩,?_⟩
    have x:=s.toShape.upCount (j:=a-7) (by omega)
    have count:Chain.stock a Q+6=pop P a (a+(a-7)):=by
      rw [show a+(a-7)=2*a-7 by omega,Rim.popAdd P (j:=a+6) (by omega) (by omega),
        popfull (fun x _ l=>s.toShape.full _ (by omega)),Chain.stock,show Q=cut a 8 P (a-1) by rfl,
        Rim.cPop (by omega) (by omega)]
      omega
    rw [ite_eq_right (by omega)] at x
    unfold Tower.kind
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    omega
  have u:Jet.digits Q (2*a-7) 7=3+4*(z%8192%16) := by
    have q:Jet.digits Q (2*a-7) 7=Jet.digits P (2*a-7) 6:=by
      rw [Jet.digits,bit0 (by unfold Q cut D; intro p;exact p.2 (by omega)),Nat.zero_mul,Nat.add_zero]
      apply Jet.digEq;intro j h;apply and_iff_left;unfold D;omega
    rw [q,show 6=2+4 by decide,River.joinDigits,s.upperBits,ite_eq_right (by omega),
      show 2*a-7+2=2*a-5+0 by omega,s.chunk (by decide)]
    omega
  have l:Jet.digits Q (a-7) 13=8127:=by
    rw [Jet.digDrop (P:=P) (i:=6) (by decide) (s.toShape.full _ (by omega))
      (by intro j d;unfold Q cut D;apply and_congr_right;intro _;omega),
      Jet.digFull (by intro j h;exact s.toShape.full _ (by omega))]
  rw [goodAt,and_iff_right (s.toShape.full _ (by omega)),Tower.loss lo o hg row shape,finalT,ite_eq_right (by omega)]
  have val:Tower.word a Q=8127+8192*(3+4*(z%8192%16)):=by rw [Tower.word,u,l,Nat.add_comm]
  rw [show cut a 8 P (a-1)=Q by rfl,val]
theorem final :
    goodAt a 8 (Regular.mark a g) P (a-1) ↔ finalT g b (z%8192) := by
  by_cases e:b<8
  · exact s.lastLow e
  exact s.lastHigh (by omega)
end Scene
#print axioms Scene.final

end
end Interval.Eight.Sunset

