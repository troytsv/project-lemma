import TinyEightTowerRow
import TinyEightLow
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a g w x i : Nat} {P:Board}

theorem Row.noLight (lo:31≤a) (hg:g=3∨g=4) (b:Row a P w) :
    (Packed.up 20 (see 6) (gate g) 20).testBit w ↔ Regular.mark a g P := by
  rw [see_ok (by decide) b.small]
  have v:=b.view lo
  rcases hg with rfl|rfl
  · have p:west a P≠0:=by
      rw [west,popfull (fun z _ _=>b.full z (by omega))];omega
    rw [Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok lo v]
    simp only [p,false_and,false_or];exact Iff.rfl
  have p:pop P 6 (a-16)≠0:=by
    rw [popfull (fun z _ _=>b.full z (by omega))];omega
  rw [Regular.mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read v]
  simp only [p,false_and,or_false];exact Iff.rfl

theorem Row.short (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (b:Row a P w) (l:i≤6)
    (cap:Roof a (cut a 8 P i)) :
    (term g i).testBit (viewKey i w) ↔ Loss a 8 (Regular.mark a g) (cut a 8 P i) := by
  have v:=b.lowView lo l
  have e: ∀ y, a-16≤y → y≤a-7 → pop (cut a 8 P i) 6 y =
        if i=6 then y-7 else y-6 := by
    intro y u t
    split
    · subst i
      have d:=popDrop (Q:=cut a 8 P 6) (Nat.le_refl 6) (show 6<y by omega)
        (b.full 6 (by omega)) (fun k r s=>by rw [cut];apply and_congr_right;intro _;unfold D;omega)
      rw [popfull (fun z _ _=>b.full z (by omega))] at d;omega
    exact popfull (fun z u t=>⟨b.full z (by omega),by unfold D;omega⟩)
  rcases hg with rfl|rfl
  · rw [Regular.mark,ite_eq_left rfl,Cube.Head.terminal lo cap v,Cube.Head.accepts,Cube.Head.ledger]
    have z:=e (a-15) (by omega) (by omega)
    have d:=e (a-7) (by omega) (by omega)
    rw [Rim.popAdd _ (show 6≤a-15 by omega) (show a-15≤a-7 by omega)] at d
    unfold west east term
    rw [ite_eq_left rfl]
    split <;> (split at z <;>split at d <;>repeat' first|exact Iff.rfl|omega|split)
  rw [Regular.mark,ite_eq_right (by decide),Cube.Next.terminal lo cap v,Cube.Next.accepts,Cube.Next.ledger]
  have z:=e (a-16) (by omega) (by omega)
  have d:=e (a-7) (by omega) (by omega)
  rw [Rim.popAdd _ (show 6≤a-16 by omega) (show a-16≤a-7 by omega)] at d
  unfold term
  rw [ite_eq_right (by decide:¬4=3)]
  split <;> (split at z <;>split at d <;>repeat' first|exact Iff.rfl|omega|split)

theorem Row.start (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (b:Row a P w) (l:i≤6) :
    (early g i).testBit w ↔ Loss a 8 (Regular.mark a g) (cut a 8 P i) := by
  have cap:∀ z,cut a 8 P i z → z<a+6 ∨ 2*a-7≤z ∧ z<2*a:=by
    rintro z ⟨p,h⟩;have:=b.cap _ p;unfold D at h;omega
  rw [early,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_and,Bool.and_eq_true,inv_ok b.small,below_ok,see_ok l b.small,seek_ok l b.small]
  by_cases h:w<2^(13+i)
  · have roof:Roof a (cut a 8 P i):=by
      intro z p
      rcases cap z p with v|⟨e,r⟩
      · exact v
      have t:=p.2
      unfold D at t
      have y:13+i≤13+(z-(2*a-7)):=by omega
      have v:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) y))
      have q:=(b.read (13+(z-(2*a-7))) (by omega)).mpr
        (show P _ from by rw [pt,ite_eq_right (by omega),show 2*a-7+(13+(z-(2*a-7))-13)=z by omega];exact p.1)
      rw [v] at q;contradiction
    simp only [h,true_and,not_true,false_and,or_false]
    exact b.short lo o hg l roof
  have pos:0<hiKey i w:=by
    unfold hiKey
    rw [Nat.div_div_eq_div_mul,←Nat.pow_add]
    exact Nat.mul_pos (Nat.div_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  simp only [h,false_and,not_false_eq_true,true_and,false_or]
  exact (Rock.loss lo o hg (b.front.cutAt (Nat.zero_le _)) cap l (fun q=>q.2 (.inl rfl))
    (fun j u d=>⟨b.full _ (by omega),by unfold D;omega⟩) (b.lowView lo l) (b.lowHigh lo l) pos).symm

end
end Interval.Eight.Tower
