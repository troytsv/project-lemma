import EightJetEndKnock
import EightJetEndCert
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}
def Complete := Slice registry total 0 total

theorem Base.low (b:Base a P f) (tab:Complete) (r:arc i j) :
    together a P i (pos a j) := by
  have lo:=b.lo
  have w:=r
  simp only [arc,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at w
  have r0:i<11:=by omega
  have r1:j<39:=by omega
  have h:Pick a i i:=by unfold Pick pos;repeat' first|omega|split
  have u:Pick a j (pos a j):=by unfold Pick;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have c:(i=5 ∧ 2*a-2≤pos a j ∧ pos a j<2*a+5) ∨
      (6≤i ∧ i≤10 ∧ a≤pos a j ∧ pos a j≤a+5 ∧ pos a j<i+a) := by
    unfold pos;repeat' first|omega|split
  have p:P i:=b.active (by omega) (by omega)
  have q:P (pos a j):=by
    rw [b.body _ (by omega)];unfold initial hole;omega
  have y:cut a 8 P i (pos a j):=⟨q,by unfold D;omega⟩
  apply punch p q y.2 (by unfold D;omega)
  refine proof lo tab ?_ (onList f (by omega:i<40) (by omega:j<40) (.inl r))
  rw [gateKey,ite_eq_right (by omega),Nat.or_zero]
  have z:mass a (duo a 8 P i (pos a j))=0:=by
    apply massZero
    have d:=massDrop lo (by omega) h p (by omega)
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at d;omega
  have t:=(originBits f ⟨26,by decide⟩).mpr (by right;decide)
  have si:=side ⟨i,by omega⟩;have sj:=side ⟨j,by omega⟩
  dsimp only at si sj t
  refine ⟨?_,((b.row.after lo (by omega) h).after lo (by omega) u),?_,?_,fun _=>z⟩
  · rintro d ⟨⟨t,e⟩,g⟩;refine ⟨b.front.1 _ t,?_⟩;unfold D at e g;omega
  · have a1:=bandDrop lo (by omega) h p
    have a2:=bandDrop lo (by omega) u y
    rw [ite_eq_right (by omega)] at a1 a2
    rw [takeBit,takeBit,si.1,sj.1,duo,show band a (cut a 8 (cut a 8 P i) (pos a j))=band a P by omega]
    exact iff_of_true ⟨⟨t,by omega⟩,by omega⟩ b.center
  rw [takeBit,takeBit,si.2.1,z]
  exact iff_of_false (fun x=>by have:=x.1.2.1;omega) (by decide)

theorem Base.high (b:Base a P f) (tab:Complete) (r:buckle f i j)
    (d:Pick a j y) (p:P y) :
    together a P (pos a i) y := by
  have lo:=b.lo
  have w:=r

  have opts:(i=15 ∧ ((f=true ∧ j=32) ∨ (f=false ∧ j=39))) ∨
      (i=17 ∧ (27≤j ∧ j≤30 ∨ j=39)):=by
    cases f <;>simp [buckle] at w ⊢ <;>exact w
  have h:(i=15 ∨ i=17) ∧ 27≤j ∧ j<40:=by omega
  have u:Pick a i (pos a i):=by unfold Pick;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have dist:(i=15 ∧ pos a i=a+1 ∧ ((a+11≤y ∧ y<2*a-7) ∨ (f=true ∧ y=2*a-2))) ∨
      (i=17 ∧ pos a i=a+3 ∧ a+11≤y ∧ y≤2*a-4):=by
    unfold Pick pos at d
    unfold pos
    rcases opts with ⟨t,⟨q,z⟩|⟨q,z⟩⟩|⟨t,z⟩
    · subst i j;simp at d;left;exact ⟨rfl,by simp;omega,.inr ⟨q,by omega⟩⟩
    · subst i j;simp at d;left;exact ⟨rfl,by simp;omega,.inl d⟩
    right;repeat' first|omega|split at d|split
  have l:P (pos a i):=b.active (by omega) (by omega)
  have v:cut a 8 P (pos a i) y:=⟨p,by unfold D;omega⟩
  apply punch l p v.2 (by unfold D;omega)
  refine proof lo tab ?_ (onList f (by omega:i<40) h.2.2 (.inr r))
  have g:=gateBits f ⟨i,by omega⟩ ⟨j,by omega⟩ r
  dsimp only at g
  refine ⟨?_,?_,iff_of_true g.1 ?_,?_,fun w=>(w g.2.1).elim⟩
  · rintro z ⟨⟨p,t⟩,l⟩
    have n:f=true→z<3*a-15:=fun w=>b.roof w _ p
    refine ⟨b.front.1 _ p,?_⟩
    unfold D at t l
    rcases dist with ⟨_,e,t1|⟨q,z⟩⟩|⟨_,e,t1⟩
    · omega
    · have:=n q;omega
    omega
  · intro k t e
    have d0:=((b.row.after lo (by omega) u).after lo h.2.2 d) k t e
    rw [gateKey,Nat.testBit_or,Bool.or_eq_true]
    split
    · rw [Nat.testBit_two_pow];simp [show (39:Nat)≠k by omega];exact d0
    simp;exact d0
  · have a1:=bandDrop lo (by omega) u l
    have a2:=bandDrop lo h.2.2 d v
    rw [ite_eq_right (by omega)] at a1 a2
    rw [duo,show band a (cut a 8 (cut a 8 P (pos a i)) y)=band a P by omega]
    exact b.center
  have a1:=massDrop lo (by omega) u l (by omega)
  have a2:=massDrop lo h.2.2 d v (by omega)
  rw [ite_eq_right (show i≠39 by omega),ite_eq_left (by omega)] at a1
  rw [ite_eq_left (show 11≤j ∧ j≠25 by omega)] at a2
  have q:=b.stock
  rw [g.2.2,duo]
  have v1:=originBits f ⟨39,by decide⟩
  dsimp only at v1
  rw [v1] at q
  cases f <;>simp at q ⊢ <;>split at a2 <;>omega
end
end Interval.Eight.Jet.End
