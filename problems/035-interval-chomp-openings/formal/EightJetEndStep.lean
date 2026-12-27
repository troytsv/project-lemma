import EightJetEndGeometry
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

theorem Frame.select (b:Frame a P m) (h:i<40) (l:m.testBit i) : ∃x,P x ∧ Pick a i x := by
  unfold Pick;split
  · next d=>
    subst i
    obtain ⟨x,v,w,t⟩:=popPoint (show band a P≠0 by have:=b.center.mp l;omega)
    exact ⟨x,t,v,w⟩
  split
  · next d=>
    subst i
    obtain ⟨x,v,w,t⟩:=popPoint (show mass a P≠0 by have:=b.stock.mp l;omega)
    exact ⟨x,t,v,w⟩
  exact ⟨_,(b.data i (by omega) (by omega)).mp l,rfl⟩

theorem geometry2 (lo:31≤a) (h:i<40) (p:Pick a i x) :
    (12≤x ∧ x<a-12 ↔ i=26) ∧ (a+11≤x ∧ x<2*a-7 ↔ i=39) ∧
      (11≤x ↔ 11≤i) ∧ (x=11 ↔ i=25) ∧ (i<11 → x=i) ∧ (11<x→i≠26→a-3≤x) := by
  unfold Pick pos at p
  repeat' first|omega|split at p

theorem bandDrop (lo:31≤a) (h:i<40) (p:Pick a i x) (t:P x) :
    band a (cut a 8 P x)+(if i=26 then 1 else 0)=band a P := by
  have z:=geometry2 lo h p
  unfold band
  split
  · exact popDrop (by omega) (by omega) t (by
      intro j l u;rw [cut];apply and_congr_right;intro _;unfold D;omega)
  rw [Nat.add_zero];apply popEq
  intro j l u;apply and_iff_left;unfold D;omega

theorem massDrop (lo:31≤a) (h:i<40) (p:Pick a i x) (t:P x) (r:i≠26) :
    mass a (cut a 8 P x)+(if i=39 then 1 else 0)=
      if 11≤i ∧ i≠25 then mass a P else 0 := by
  have z:=geometry2 lo h p
  unfold mass
  by_cases l:11≤i ∧ i≠25
  · rw [ite_eq_left l];split
    · exact popDrop (by omega) (by omega) t (by
        intro j l u;rw [cut];apply and_congr_right;intro _;unfold D;omega)
    rw [Nat.add_zero];apply popEq
    intro j l u;apply and_iff_left;unfold D;omega
  rw [ite_eq_right l,ite_eq_right (by omega),Nat.add_zero]
  apply pop0
  intro j l u d;apply d.2;unfold D;omega

theorem massZero (t:mass a P=0) (x:Nat) : mass a (cut a 8 P x)=0 := by
  apply Classical.byContradiction;intro h
  obtain ⟨j,l,r,p⟩:=popPoint (show pop (cut a 8 P x) (a+11) (2*a-7) ≠ 0 from h)
  have q:=popDrop (Q:=cut a 8 P j) l r p.1
    (by intro z h w;rw [cut];apply and_congr_right;intro _;unfold D;omega)
  unfold mass at t;omega

theorem Frame.step (b:Frame a P m) (lo:31≤a) (h:i<40) (p:Pick a i x)
    (q:P x) (bit:m.testBit i) (r:ready m i) : Frame a (cut a 8 P x) (move m i) := by
  have c:=bandDrop lo h p q
  have s:=side ⟨i,h⟩;dsimp only at s
  simp only [ready,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at r
  refine ⟨fun _ d=>b.cap _ d.1,b.data.after lo h p,?_,?_,?_⟩
  · rw [takeBit,s.1,b.center]
    split at c
    · next d=>subst i;have:=b.center.mp bit;omega
    omega
  · rw [takeBit,s.2.1,b.stock]
    by_cases e:i=26
    · have t:=b.small (Bool.eq_false_iff.mp (r.resolve_right (by omega)))
      rw [massZero t,t];omega
    have d:=massDrop lo h p q e
    by_cases k:i=39
    · subst i;have:=b.stock.mp bit;simp at d;omega
    split at d <;>split at d <;>omega
  rw [takeBit,s.2.2]
  intro y
  by_cases v:m.testBit 40=true
  · have z:i≠26:=r.resolve_left (by rw [v];decide)
    have d:=massDrop lo h p q z
    have e:=mt (fun k=>And.intro v k) y
    rw [ite_eq_right (show ¬(11≤i ∧ i≠25) by omega)] at d;omega
  exact massZero (b.small v) _

end
end Interval.Eight.Jet.End
