import NearLineMiddleFringeTurn
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Turn.move (s : Size a c) (h : Turn a c l P)
    (u : a+2≤x) (d : x<2*a-1) (p : P x) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  obtain ⟨j,b,v,ne,r⟩ : ∃ j, a+2≤j ∧ j≤a+3 ∧ x≠j ∧ min x j=a+2 := by
    by_cases g : x=a+2
    · exact ⟨a+3,by omega,by omega,by omega,by omega⟩
    exact ⟨a+2,by omega,by omega,g,by omega⟩
  have q:= (h.row j (by omega) (by omega)).mpr (by omega)
  let Q:=duo a c P x j
  have f : Frame a c Q:=duoFrame h.toFrame (by omega) (by omega)
  have eb : above a Q%2=0 := by
    have z : above a Q+2=above a P:=duoCount p q ne (by omega) (by omega) (by omega)
      (by omega) (by omega) c
    have :=h.eb s;omega
  have m : H a c Q 2+(if a+k a c+2≤x then 1 else 0)=H a c P 2 := by
    split
    · apply popDrop (by omega) (by omega) p
      intro z b v;unfold Q;rw [duoBefore (by omega) (by omega)]
      apply and_congr_right;intro;omega
    unfold H
    rw [Nat.add_zero];apply popEq
    intro z l d;exact duoSame (by omega) (by omega) (by omega) (by omega)
  have :=h.back s (i:=2) (by omega)
  have many : 3≤H a c Q 2 :=by split at m <;> omega
  have B (z) (l : a≤z) (d : z<2*a) : Q z ↔ z≠a+c ∧ z≠2*a-3 ∧ z≠2*a-2 ∧ z≠x ∧ z≠j := by
    unfold Q;rw [duoBefore (by omega) (by omega),h.row _ l d];omega
  have last := (B (2*a-1) (by omega) (by omega)).mpr (by omega)
  have tail : ∀ z,2*a-3≤z → z<2*a-1 → ¬Q z := by
    intro z l d;rw [B _ (by omega) (by omega)];omega
  obtain ⟨i,u,v,n,w⟩ :=show ∃ i,c-4≤i ∧ i<c-2 ∧ Q (a+i) ∧
      ∀ z,a+k a c+i≤z → z<2*a-1 → ¬Q z from by
    by_cases e : x=a+(c-3)
    · exact ⟨c-4,by omega,by omega,(B _ (by omega) (by omega)).mpr (by omega),
        fun _ _ _ =>tail _ (by omega) (by omega)⟩
    exact ⟨c-3,by omega,by omega,(B _ (by omega) (by omega)).mpr (by omega),
      fun _ _ _ =>tail _ (by omega) (by omega)⟩
  obtain ⟨t,t1,t2,d,g⟩:=swing s last (by omega) v n w
  apply done (survives q ne.symm (by omega))
  change Loss a c off Q
  apply anchor (x:=2) (r:=2) (t:=t) s (lowLaw s) (Table.highRule s) (common s).hall
  have := h.lo
  refine ⟨⟨f,by omega,by omega,rfl,by omega,rfl,eb,?_,?_,?_⟩,
    by omega,by omega,t2,last,g,d,by omega⟩
  · intro h;have :=(B _ (by omega) (by omega)).mp h;omega
  · intro z b d _
    change Q z ↔ Q (z+1)
    rw [B _ (by omega) (by omega),B _ (by omega) (by omega)];omega
  intro z b;unfold Q;rw [duoEq,h.col _ b];unfold D;omega

#print axioms Turn.move

end
end NearPass.Index
