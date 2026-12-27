import NearLineMiddleAnchorGapLow
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Node.wide (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (pl : ProtectedLaw a c) (f : Node a c l v P)
    (d : a+(c-2)≤i) (u : i<2*a-1) (p : P i)
    (n : i=2*a-2 → ¬P (a+(c-3)))
    (safe : pairs (cut a c P i) (2*a+(c-2)) (2*a+k a c)) :
    won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  obtain ⟨y,b',e,q,g⟩ : ∃ y, 2*a<y ∧ y<2*a+(c-2) ∧ P y ∧ (y=2*a+1 ∨ l=1) := by
    by_cases g : l=1
    · obtain ⟨y,d,v,p,n⟩ := popOther (Nat.le_refl _) (by omega) f.c0 f.even
      exact ⟨_,by omega,v,p,.inr g⟩
    exact ⟨_,by omega,by omega,f.front 1 (by omega),.inl rfl⟩
  let Q := duo a c P i y
  have b : above a Q+1=above a P := popDrop (by omega) (by omega) p
    (fun z j v => (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _=>and_iff_left (by omega))))
  have ec : T a Q (c-2)+1=T a P (c-2) := popDrop (by omega) (by omega) q
    (fun z j v => (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _=>and_iff_right (by omega))))
  have lu : U a Q (c-2)=U a P (c-2) :=
    popEq (fun z b v=>duoSame (by omega) (by omega) (by omega) (by omega))
  have last : Q (2*a-1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.last s)
  have gap : ¬Q (2*a+1) := by
    intro p;rcases g with k'|k'
    · have := p.2;unfold D at this;omega
    subst l;exact f.hole p.1.1
  have before : ∀ j, j<1 → Q (2*a+j) := by
    intro j h;rw [show 2*a+j=2*a by omega]
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  have frame : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  have := f.eb;have := f.even;have := f.low
  have low : Q (a+1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1
  have run : Guarded.Run a c 1 Q := fun j l u p m => by
    by_cases k : 1<j
    · exact False.elim (m _ (Nat.le_refl _) k low)
    omega
  apply done (survives q (by omega) (by omega))
  change Loss a c off Q
  by_cases tail : ∃ z, 2*a+(c-2)≤z ∧ Q z
  · obtain ⟨z,h,q⟩ := tail
    have := f.roof z q.1.1
    have w : ∀ j,j<c-2 → Q (a+j) :=
      fun j v => Hall.forced s frame q (by omega) (by omega) (by omega) (by omega)
    have m : i≠2*a-2 := fun r => n r (w _ (by omega)).1.1
    refine LowC.wideGood s ll hl hh pl (r:=1)
      ⟨frame,fun z q => f.roof z q.1.1,by omega,by omega,rfl,before,gap,w,last,
        (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.pen s),by omega,by omega,?_⟩
    exact safe.byEq (by omega) (fun z b v => ⟨And.left,fun p=>survives p (by omega) (by omega)⟩)
  have bound : ∀ z, Q z → z<2*a+(c-2) := fun z p =>
    Nat.lt_of_not_ge (fun b => tail ⟨z,b,p⟩)
  have e' : T a Q a=T a Q (c-2) := by
    unfold T;rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (fun z b _ p=>by have := bound z p;omega),Nat.add_zero]
  by_cases h : i=2*a-2
  · exact gapGood s ll hl hh (r:=1) ⟨⟨frame,bound,by omega,by omega,before,gap⟩,rfl,
      by omega,by omega,by omega,last,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((f.high _ (by omega) (by omega)).mpr (by omega)),fun p=>n h p.1.1,run⟩
  exact pl.odd frame bound (by omega) (by omega) rfl before gap (by omega) (by omega)
    (by omega) last ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.pen s)) run
end
end NearPass.Anchor.Gap
