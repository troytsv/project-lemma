import NearLineMiddleAnchorReserveDrop
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Court.play (s : Size a c) (f : Court a c q P)
    (l : 1≤h) (v : t<c-2) (e : t%2=0) (g : Cut a t h x)
    (p : P x) (run : Run P (3*a) (3*a+u))
    (tail : (h+1=t ∧ u=h) ∨
      (h+1≠t ∧ u+2≤h ∧ h≤u+3 ∧ P (3*a+u) ∧ (h=u+3 → h=t) ∧ (h≠t ∨ h=u+3 → ¬P (3*a+(u+1))))) :
    ¬ goodAt a c off P (a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have panel:=f.panel s l v e g
  unfold Cut at g
  have sep : u=h ∨ (u+2≤h ∧ h≤u+3 ∧ (h=u+3 → h=t)) := by
    rcases tail with g|⟨_,_,_,_,z,_⟩<;>omega
  refine refute (y:=x) ⟨⟨p,by unfold D;omega⟩,fall s (P:=duo a c P (a+t) x) (r:=h) (u:=u) ⟨panel,?_,?_,?_,?_⟩⟩
  · rcases tail with o|⟨_,u,b,p,_,_⟩
    · exact .inl o.2
    exact .inr ⟨u,b,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  · intro z d r
    have :=panel.roof _ r
    have m := r.2;unfold D at m
    by_cases b : z=3*a+(u+1)
    · rcases tail with w|⟨_,_,_,_,_,k⟩
      · omega
      exact k (by omega) (b ▸ r.1.1)
    omega
  · obtain ⟨m,d⟩:=run
    exact ⟨_,d.byEq (fun _ _ _=>by rw [duoEq];exact and_iff_left (by unfold D;omega))⟩
  rintro w ⟨d,q,n⟩
  have m:=q.1.2;have k:=q.2;unfold D at m k
  have b : ∀ j,h≤j → j≤c-3 → j≠h → j≠t → w≤j := by
    intro j l y _ _
    apply Classical.byContradiction;intro z
    exact n j l (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.left s _ (by omega)))
  by_cases r : h+1=t
  · have :=b (h+2) (by omega) (by omega) (by omega) (by omega);omega
  have :=b (h+1) (by omega) (by omega) (by omega) (by omega);omega

theorem Court.lowB (s : Size a c) (f : Court a c q P)
    (l : 0<t) (v : t<c-2) (e : t%2=0) : ¬ goodAt a c off P (a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨u,b,p,⟨d,run⟩,j⟩:=f.reserve
  by_cases h : t-1≤u
  · rcases run.trim (i:=3*a+(t-1)) (by omega) (by omega) with g|⟨m,_,_,_,_,g,i,w⟩
    · exact f.play s (h:=t-1) (u:=t-1) (by omega) v e (.inr ⟨by omega,by omega,rfl⟩)
        (f.left s _ (by omega)) ⟨_,g⟩ (.inl ⟨by omega,rfl⟩)
    rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at g i
    exact f.play s (h:=t) (u:=t-2) (by omega) v e (.inl ⟨rfl,rfl⟩) w
      ⟨_,g⟩ (.inr ⟨by omega,by omega,by omega,i,by omega,by intros;omega⟩)
  rcases j with k|⟨o,t',n,q⟩
  · omega
  by_cases m : t=u+3
  · apply f.play s (h:=t) (u:=u) (by omega) v e (.inl ⟨rfl,rfl⟩) _
      ⟨_,run⟩ (.inr ⟨by omega,by omega,by omega,p,by omega,fun _=>n⟩)
    rwa [show t-1=u+2 by omega]
  exact f.play s (h:=u+2) (u:=u) (by omega) v e (.inr ⟨by omega,by omega,rfl⟩)
    (f.left s _ (by omega)) ⟨_,run⟩ (.inr ⟨by omega,by omega,by omega,p,by omega,fun _=>n⟩)
end
end NearPass.Anchor.Reserve
