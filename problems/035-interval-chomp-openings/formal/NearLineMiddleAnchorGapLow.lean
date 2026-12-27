import NearLineMiddleAnchorGapPairs
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Node.small (s : Size a c) (sl : ShortLaw a c) (f : Node a c l v P)
    (u : v=2) (d : ∀ z,P z → z<2*a+3) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  have n := f.cnt s;rw [ite_eq_left u] at n
  rcases f.mode with g|⟨_,e,p⟩
  · omega
  exact sl.two (f.atTwo s e p d) f.eb f.b2 (f.last s) (by omega) (by omega) (by omega)
    (Guarded.lastH s (f.last s)) f.low

theorem Node.four (s : Size a c) (f : Node a c l v P)
    (u : v=2) (d : ∃ z, P z ∧ 2*a+3≤z) : P (a+3) ∧ P (a+4) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  obtain ⟨z,p,b⟩ := d
  have h := f.roof z p
  rcases f.mode with g|⟨_,e,q⟩
  · omega
  have n := f.total s
  unfold T at n
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega)] at n
  have g : pop P (2*a) (2*a+3)+1=2*a+3-2*a := Spine.missingCount (i:=2*a+1)
    (by omega) (by omega) (by
      intro i l r
      by_cases j : i=2*a+1
      · rw [j,←e];exact iff_of_false f.hole (by omega)
      have r : P i := by
        by_cases g : i=2*a
        · subst i;exact f.c0
        rw [show i=2*a+2 by omega];exact q
      exact iff_of_true r j)
  obtain ⟨y,d,r,w,m⟩ := popOther b (by omega : z<2*a+a) p
    (show pop P (2*a+3) (2*a+a)%2=0 by omega)
  refine ⟨f.c3 s p b,?_⟩
  obtain ⟨i,p,b⟩ : ∃ i, P (2*a+i) ∧ 4≤i := by
    by_cases g : 2*a+4≤z
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z);exact ⟨i,p,by omega⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤y);exact ⟨i,w,by omega⟩
  have := f.roof _ p
  exact Hall.forced s f.toFrame p (by omega) (by omega) (by omega) (by omega)

theorem Node.hit (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Node a c l v P)
    (g : v=2 → ∃ z, P z ∧ 2*a+3≤z)
    (n : 1<l ∨ v=2)
    (u : a<i) (d : i<a+(c-2) ∨ i=2*a-2 ∧ P (a+(c-3))) (p : P i) :
    won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  by_cases b : i=a+1 ∨ l=1 ∧ i=a+2
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤i)
    have w : T a P i=1 := popSingle (by omega) (by omega) f.c0 (by
      intro z g u p;have t : z≠2*a+l := fun e => f.hole (e ▸ p);omega)
    exact LowC.hitLow s ll f.toFrame f.low (by omega) (Guarded.lastH s (f.last s))
      (f.last s) (by omega) p f.b1 f.c0 (.inr (by omega))
  obtain ⟨j,q,e,h,r⟩ : ∃ j, P j ∧ i≠j ∧ j<a+(c-2) ∧
      (1<l ∧ min i j=a+2 ∨ l=1 ∧ v=2 ∧ min i j=a+3) := by
    by_cases j : l=1
    · obtain ⟨m,k⟩ := f.four s (by omega) (g (by omega))
      by_cases t : i=a+3
      · exact ⟨_,k,by omega,by omega,by omega⟩
      exact ⟨_,m,t,by omega,by omega⟩
    by_cases t : i=a+2
    · exact ⟨_,f.row 3 (.inl (by omega)),by omega,by omega,by omega⟩
    exact ⟨_,f.b2,t,by omega,by omega⟩
  exact done (survives q e.symm (by omega)) (f.pair s ll hl hh sl p q e d h r)

end
end NearPass.Anchor.Gap
