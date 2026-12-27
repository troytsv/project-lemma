import NearLineMiddleCanopyOnePoint
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Point.short (s : Size a c) (h : Point a c P)
    (l : a+3≤x) (d : x<2*a-1) (p : P x) : won a c (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  obtain ⟨j,b,v,ne,r⟩ : ∃ j, a+3≤j ∧ j≤a+4 ∧ x≠j ∧ min x j=a+3 := by
    by_cases g : x=a+3
    · exact ⟨a+4,by omega,by omega,by omega,by omega⟩
    exact ⟨a+3,by omega,by omega,g,by omega⟩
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
  have tw : Twin a c 2 Q := by
    refine ⟨f,(B _ (by omega) (by omega)).mpr (by omega),(B _ (by omega) (by omega)).mpr (by omega),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((h.col _ (by omega)).mpr (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((h.col _ (by omega)).mpr (by omega)),?_⟩
    intro z w l
    have :=(h.col _ l).mp w.1.1;have g:=w.1.2;have k:=w.2;unfold D at g k;omega
  have b2 := (B (a+2) (by omega) (by omega)).mpr (by omega)
  have last := (B (2*a-1) (by omega) (by omega)).mpr (by omega)
  have tail : ∀ z,2*a-3≤z → z<2*a-1 → ¬Q z := by
    intro z l d;rw [B _ (by omega) (by omega)];omega
  apply done (survives q ne.symm (by omega))
  change Loss a c off Q
  by_cases ev : H a c Q 2%2=0
  · obtain ⟨i,u,v,n,w⟩ :=show ∃ i,c-4≤i ∧ i<c-2 ∧ Q (a+i) ∧
        ∀ z,a+k a c+i≤z → z<2*a-1 → ¬Q z from by
      by_cases e : x=a+(c-3)
      · exact ⟨c-4,by omega,by omega,(B _ (by omega) (by omega)).mpr (by omega),
          fun _ _ _ =>tail _ (by omega) (by omega)⟩
      exact ⟨c-3,by omega,by omega,(B _ (by omega) (by omega)).mpr (by omega),
        fun _ _ _ =>tail _ (by omega) (by omega)⟩
    obtain ⟨t,t1,t2,d,g⟩:=swing s last (by omega) v n w
    exact (Table.shortRule s).two tw eb b2 last ev t1 t2 d g
  have x' : x<a+k a c+2 := by split at m <;> omega
  refine Pen.wide s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    ⟨tw,eb,b2,last,by omega,many,tail,(B _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
  · by_cases w : x=a+(c-2)
    · exact ⟨a+(c-1),by omega,by omega,(B _ (by omega) (by omega)).mpr (by omega)⟩
    exact ⟨a+(c-2),by omega,by omega,(B _ (by omega) (by omega)).mpr (by omega)⟩
  obtain ⟨i,y,r1,r2,r3,e1,e2⟩ : ∃ i y,c-5≤i ∧ i<y ∧ y<c-2 ∧ a+i≠x ∧ a+y≠x := by
    by_cases q : a+(c-5)=x
    · exact ⟨c-4,c-3,by omega,by omega,by omega,by omega,by omega⟩
    by_cases q' : a+(c-4)=x
    · exact ⟨c-5,c-3,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨c-5,c-4,by omega,by omega,by omega,q,q'⟩
  exact ⟨i,y,r1,r2,r3,(B _ (by omega) (by omega)).mpr (by omega),
    (B _ (by omega) (by omega)).mpr (by omega)⟩

#print axioms Point.short

end
end NearPass.Index.Single
