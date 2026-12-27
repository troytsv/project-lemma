import RotorBoardColumn
namespace Interval.Rotor
noncomputable section
variable {F:Form} {a k b t i j p q r : Nat} {H : Nat → Nat} {P : Board}
variable {L : Nat → (Nat → Nat) → Prop}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- The first absent legal cell in each column is bounded by both cuts.
The first move fixes one column exactly, including on a board with no upper
bound. -/
theorem front_word (ha:Fits F a) (f : Front a F.c (Physical.Board a F.c) (b*a+t) P)
    (kb : k≤b) (l : 1≤k) (u : k≤F.last) (hi:i<a)
    (early : k=F.last → i+F.delay≤a) (x : k*a+i<b*a+t) (p : P (k*a+i)) :
    ∃ H, Good F a k H ∧ Represents F a (cut a F.c P (k*a+i)) H ∧ Cropped F a k i b t H := by
  let T:=cut a F.c P (k*a+i)
  have closed:Front a F.c (Physical.Board a F.c) 0 T:=
    ⟨fun _ r=>f.1 _ r.1,fun _ v=>False.elim (by omega),
      fun _ r _ w d=>⟨f.2.2 _ r.1 _ w d,fun z=>r.2 (D.trans z d)⟩⟩
  obtain ⟨H,h⟩:=heights ha hi (f.1 _ p) P
  have lower (j) (hj:j<a) : k*a+i ≤ H j*a+j := by
    obtain ⟨z,w⟩:=(h j hj).1
    apply Nat.le_of_not_gt
    intro d
    exact w ⟨f.2.1 _ (by omega) z,fun v=>by unfold D at v;omega⟩
  have top (j) (hj:j<a) : H j ≤ k+cap F a i j := by
    refine (h j hj).2 _ ⟨(square ha hj).mpr ?_,fun r=>r.2 ((removal ha hi hj).mpr (by omega))⟩
    have :=(square ha hi).mp (f.1 _ p)
    by_cases d:i=j
    · subst j;rw [cap_self];omega
    have :=cap_pos (F:=F) (a:=a) d;omega
  have base (j) (hj:j<a) : k≤H j ∧ (j<i → k<H j) := by
    have :=lower j hj
    have t:¬H j*a+j<k*a+i:=by omega
    rw [row_mono hj hi] at t;omega
  refine ⟨H,⟨l,u,?_,?_,⟨i,hi,?_,early⟩,
    fun _ _ w d=>h.border ha closed w d⟩,h.rep ha closed,?_⟩
  · intro j hj
    have :=base j hj;have :=top j hj;have :=cap_le (F:=F) (a:=a) (i:=i) (j:=j);omega
  · intro j hj _ v;have :=(square ha hj).mp (h j hj).1.1;omega
  · have :=base i hi;have e:=top i hi;rw [cap_self] at e;omega
  intro j hj
  have :=base j hj;have :=top j hj
  refine ⟨by omega,?_,by omega⟩
  apply Nat.le_of_not_gt
  intro d
  obtain ⟨z,w⟩:=(h j hj).1
  have below:H j*a+j<b*a+t:=by
    by_cases e:H j<b
    · exact row_lt hj e
    have eq:H j=b:=by split at d <;> omega
    rw [eq];split at d <;> omega
  exact w ⟨f.2.1 _ below z,fun v=>by have :=(removal ha hi hj).mp v;omega⟩

#print axioms loss_iff
#print axioms front_word
end
end Interval.Rotor
