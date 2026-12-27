import NearLineMiddleAnchorPenForkMove
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Fork.short (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Fork a c l m y P) (d : l=1)
    (u : a+3≤i) (v : i<2*a-1) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have : c-2≤m ∧ m≤c-1 := by have := f.width; omega
  have := f.le; have := f.max; have := f.odd
  obtain ⟨j,n,g,e,r⟩ : ∃ j, a+3≤j ∧ j≤a+4 ∧ i≠j ∧ min i j=a+3 := by
    by_cases h : i=a+3
    · exact ⟨a+4,by omega,by omega,by omega,by omega⟩
    exact ⟨a+3,by omega,by omega,h,by omega⟩
  have q := f.yes (i:=j) (by omega) (by omega) (by omega) (by omega) (by omega)
  let Q := duo a c P i j
  obtain ⟨t,o⟩ := f.merge s (by omega) v p (by omega) g q e
  change Merged a c Q at t
  change H a c Q 2+1+(if k a c+2≤y then 1 else 0)+(if a+k a c+2≤i then 1 else 0)=c-3 at o
  have B : ∀ z, a≤z → z<2*a → z≠a+m → z≠a+y → z≠2*a-2 → z≠i → z≠j → Q z :=
    fun z l r b d h s t => (duoSame (by omega) (by omega) s t).mpr (f.yes l r b d h)
  have twin : Twin a c 2 Q := by
    refine ⟨t.toFrame,B _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      B _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((f.row _ (by omega)).mpr (by split <;> omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((f.row _ (by omega)).mpr (by split <;> omega)),?_⟩
    intro z w l
    have h := (f.row z l).mp w.1.1
    have g := w.1.2; have n := w.2; unfold D at g n; split at h <;> omega
  have b2 := B (a+2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply done (survives q e.symm (by omega))
  change Loss a c off Q
  by_cases e : H a c Q 2%2=0
  · obtain ⟨x,h,b,d,g⟩ := t.swing
    exact sl.two twin t.even b2 t.last e h b d g
  have eq : (y<2*(c-1) ∧ a+k a c+2≤i) ∨ (y=a-3 ∧ i<a+k a c+2) := by
    have := f.mode; split at o <;> split at o <;> omega
  rcases eq with ⟨b,h⟩|⟨b,h⟩
  · have n : U a Q (c-3)+1=U a P (c-3) :=
      popDrop (by omega) (by omega) q (fun z l r =>
        (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_right (by omega))))
    rw [f.prefixB s (by omega)] at n
    exact pen s ll hl hh sl ⟨twin,t.even,b2,
      B _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      t.last,by omega,singleton s (by omega) t.last
        (fun z j r => by rw [show z=2*a-2 by omega]; exact t.pen),by have := t.many; omega,
      B _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),by omega⟩
  refine wide s ll hl hh sl ⟨twin,t.even,b2,t.last,by omega,t.many,?_,
    B _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),?_,?_⟩
  · intro z u v p; have := (f.cols z (by omega) (by omega)).mp p.1.1; omega
  · obtain ⟨z,l,r,x⟩ : ∃ z, a+2*(c-1)≤z ∧ z≤a+2*(c-1)+1 ∧ z≠i := by
      by_cases q : a+2*(c-1)=i
      · exact ⟨a+2*(c-1)+1,by omega,by omega,by omega⟩
      exact ⟨_,by omega,by omega,q⟩
    exact ⟨z,by omega,by omega,B _ (by omega) (by omega) (by omega) (by omega)
      (by omega) x (by omega)⟩
  obtain ⟨x,y,l,w,u,v,k⟩ : ∃ x y, c-5≤x ∧ x<y ∧ y<c-2 ∧ a+x≠i ∧ a+y≠i := by
    by_cases q : a+(c-5)=i
    · exact ⟨c-4,c-3,by omega,by omega,by omega,by omega,by omega⟩
    by_cases q' : a+(c-4)=i
    · exact ⟨c-5,c-3,by omega,by omega,by omega,q,by omega⟩
    exact ⟨c-5,c-4,by omega,by omega,by omega,q,q'⟩
  exact ⟨x,y,l,w,u,B _ (by omega) (by omega) (by omega) (by omega) (by omega) v (by omega),
    B _ (by omega) (by omega) (by omega) (by omega) (by omega) k (by omega)⟩

end
end NearPass.Anchor.Pen
