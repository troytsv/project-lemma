import NearLineMiddleAnchorPenSmallLast
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000
structure Room (a c : Nat) (P : Board) : Prop where
  twin : Twin a c 2 P
  even : above a P%2=0
  low : P (a+2)
  last : P (2*a-1)
  high : H a c P 2%2=1
  many : 3≤H a c P 2
  tail : ∀ z, 2*a-2≤z → z<2*a-1 → ¬P z
  center : ∃ i, a+(c-2)≤i ∧ i<a+k a c+2 ∧ P i
  two : ∃ i j, c-4≤i ∧ i<j ∧ j<c-2 ∧ P (a+i) ∧ P (a+j)

theorem Room.reply (s : Size a c) (sl : ShortLaw a c) (f : Room a c P)
    (l : a+2<i) (v : i<2*a-1) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨j,h,u,q⟩ := f.center
  obtain ⟨x,y,r,t,b,xp,yp⟩ := f.two
  have edge := f.tail
  obtain ⟨z,l',v',q',e,move,n,lo,hi,pn,g⟩ :
      ∃ z, a+2<z ∧ z<2*a-1 ∧ P z ∧ z≠i ∧ (i<a+k a c+2 ∧ a+k a c+2≤z ∨
        a+k a c+2≤i ∧ z<a+k a c+2) ∧
        ∃ n, 3≤n ∧ n<c-2 ∧ duo a c P i z (a+n) ∧
          ∀ w, a+k a c+n≤w → w<2*a-1 → ¬duo a c P i z w := by
    by_cases d : a+k a c+2≤i
    · exact ⟨j,by omega,by omega,q,by omega,.inr ⟨d,u⟩,y,by omega,b,
        (duoSame (by omega) (by omega) (by omega) (by omega)).mpr yp,
        fun w l v p => edge w (by omega) v p.1.1⟩
    obtain ⟨u,h,_,p⟩ : ∃ u, a+k a c+2≤u ∧ u<2*a-1 ∧ P u ∧ (P (2*a-3) → u=2*a-3) := by
      by_cases k' : P (2*a-3)
      · exact ⟨_,by omega,by omega,k',fun _ => rfl⟩
      have m := f.many
      unfold H at m
      rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
        popSingle (l:=2*a-1) (by omega) (by omega) f.last (by intros; omega)] at m
      obtain ⟨z,j,u,q,_⟩ := popMin (show pop P (a+k a c+2) (2*a-1)≠0 by omega)
      exact ⟨_,j,u,q,fun p => False.elim (k' p)⟩
    refine ⟨u,by omega,by omega,p.1,by omega,.inl ⟨by omega,by omega⟩,?_⟩
    have no : ∀ w, 2*a-3≤w → w<2*a-1 → ¬duo a c P i u w := by
      intro w b d r
      have := r.2; unfold D at this
      by_cases m : w=2*a-3
      · have := p.2 (m ▸ r.1.1); omega
      exact edge w (by omega) d r.1.1
    by_cases z : a+x=i
    · exact ⟨y,by omega,b,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr yp,
        fun w l v => no w (by omega) v⟩
    exact ⟨x,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr xp,
      fun w l v => no w (by omega) v⟩
  let Q := duo a c P i z
  have ql : Q (2*a-1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.last
  obtain ⟨m,m1,m2,m3,m4⟩ := swing s ql lo hi pn g
  have cnt : H a c Q 2+1=H a c P 2 := by
    rcases move with ⟨r,t⟩|⟨r,t⟩
    · exact popDrop t (by omega) q' (fun z l r => (duoBefore (by omega) (by omega)).trans
        (and_congr_right (fun _ => and_iff_right (by omega))))
    exact popDrop r (by omega) p (fun z l r => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have := f.high
  have t : Twin a c 2 Q ∧ above a Q%2=0 := by
    unfold Q
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    exact LowC.twinPair s (by omega) f.twin f.even (by omega) (by omega) (by omega)
      (by omega) (by omega) p q'
  exact Hall.done (survives q' e (by omega)) (sl.two (P:=Q) t.1 t.2
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.low) ql (by omega) m1 m2 m3 m4)

theorem room (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Room a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.many; have := f.even
  obtain ⟨x,y,l,w,d,p,q⟩ := f.two
  obtain ⟨t,j,r,h,e⟩ := swing s f.last (by omega) d q (fun z l u => f.tail z (by omega) u)
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨z,u,v⟩
  by_cases b : z<a
  · apply LowC.aQuiet s ll hl f.twin.1 f.twin.2.1 _ z b ⟨u,v⟩
    intro i j g _
    have m := f.many
    by_cases b : 2<i
    · exact .inr (by rw [LowC.twinC s (by omega) (by omega) f.twin b])
    unfold H at g m; rw [Gap.add _ (j:=a+k a c+2) (by omega) (by omega)] at g; omega
  by_cases u' : 2*a≤z
  · exact LowC.twinHigh s hh (by omega) (by omega) f.twin f.even u' u v
  by_cases at0 : z=a
  · subst z; exact LowC.pure0 s hh f.twin.1 (LowC.twinBound s (by omega) f.twin) f.even u v
  by_cases last : z=2*a-1
  · subst z
    have n : above a (cut a c P (2*a-1))+1=above a P := dPop (by omega) (by omega) (by omega) u
    have t := LowC.twinDrop s (by omega) f.twin (x:=a-1) (by omega) (by omega)
    rw [show a+(a-1)=2*a-1 by omega] at t
    exact sl.last t (by omega) (fun p => p.2 (.inl rfl)) v
  by_cases a' : a+2<z
  · exact f.reply s sl a' (by omega) u v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  have g : T a P i=1 := popSingle (by omega) (by omega) f.twin.2.2.2.1 (by
    intro z l r p; have := f.twin.2.2.2.2.2 z p l; omega)
  exact LowC.hitLow s ll f.twin.1 e (by omega) h f.last (by omega) u f.twin.2.2.1
    f.twin.2.2.2.1 (.inr (by omega)) v

end
end NearPass.Anchor.Pen
