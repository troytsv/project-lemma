import NearLineMiddleAnchorGapTip
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Crown.base (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (n : Node a c l v P) (f : Crown a c h e l v P) : won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd;have := f.high;have := f.stock;have := f.oe;have := f.before;have := n.odd
  rcases n.mode with rfl|⟨rfl,rfl,_⟩
  · by_cases no : ∀ i,e+1≤i → i<c-2 → P (a+i)
    · apply n.terminal s ll hl hh
      intro i b u t
      by_cases j : i<a+e
      · exact f.shifted _ b j t
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
      rw [Nat.add_assoc]
      exact iff_of_true (by by_cases k' : i=e;exact k' ▸ f.edge;exact no _ (by omega) (by omega))
        (no _ (by omega) (by omega))
    obtain ⟨i,m,d,t,q⟩ : ∃ i,e+1≤i ∧ i<c-2 ∧ i%2=0 ∧ ¬P (a+i) := by
      apply Classical.byContradiction;intro bad;apply no
      intro i m d;apply Classical.byContradiction;intro r
      by_cases t : i%2=0
      · exact bad ⟨_,m,d,t,r⟩
      have y := f.aligned (a+(i-1)) (by omega) (by omega) (by omega)
      rw [show a+(i-1)+1=a+i by omega] at y
      exact bad ⟨i-1,by omega,by omega,by omega,fun p=>r (y.mp p)⟩
    apply f.reply s ll hl tl ol n (w:=i+1) (by omega) (by omega) _ _ (.inr (by simpa using q))
    · have z := f.aligned (a+i) (by omega) (by omega) (by omega)
      have g := (f.aligned.sub (i:=a+i) (by omega) (Nat.le_refl _) (by omega)).even (by omega)
      have v := n.low;unfold U at *
      rw [Gap.add _ (j:=a+i) (by omega) (by omega)] at v
      rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+i by omega),bit0 q]
      omega
    unfold H;rw [popfull (fun z l u=>(n.high _ (by omega) u).mpr (by omega))];omega
  apply f.reply s ll hl tl ol n (w:=2) (by omega) (by omega) _ _ (.inl rfl)
  · unfold U;rw [popfull (by
      intro z b u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b;exact n.row _ (.inr (by omega)))];omega
  have z := n.cnt s;rw [ite_eq_left rfl] at z;omega

end
end NearPass.Anchor.Gap
