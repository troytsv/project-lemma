import NearLineMiddleFringeRailTurns
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Tilt.startMove (s : Size a c) (u : Tilt a c h r P) : won a c (cut a c P a) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  have a0:=u.front a (by omega) (by omega)
  obtain ⟨b,j,m,o⟩:=shiftMin s (by omega) (by omega) (by omega)
    (u.shifted.sub (Nat.le_refl _) (by omega) rfl) u.guard
  apply oddZero (t:=b+1) s (lowLaw s) u.toFrame a0 (by omega) (by omega) _ _ ⟨_,by omega,m,o⟩
  · unfold U
    rw [firstBit a0 (by omega),Gap.add _ (j:=a+b) (by omega) (by omega)]
    rw [pop0 (l:=a+1) (r:=a+b) (by
      intro z l v p
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      exact m.2 i (by omega) (survives p (by omega) (by omega))),
      popfull (l:=a+b) (by intro z l v; rw [show z=a+b by omega]; exact m.1.1)]
    omega
  unfold H;rw [popfull (fun z l v=>u.high _ (by omega) v)];omega

theorem Tilt.side (s : Size a c) (u : Tilt a c h r P) (j:c-2≤i) (t:i<a) (p:P (a+i)) :
    pair a c P (a+i) (2*a) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  have zc:=u.col s (i:=0) (by omega)
  have b:above a (duo a c P (a+i) (2*a))+1=above a P:=by
    unfold above duo;rw [cPop (by omega) (by omega)];exact dPop (by omega) (by omega) (by omega) p
  have :=u.count
  have t:T a (duo a c P (a+i) (2*a)) a+1=T a P a:=by
    exact popDrop (by omega) (by omega) zc (fun z b v=>by
      rw [duoEq,u.row _ b (by omega)];unfold D;omega)
  rw [u.ct s (by omega)] at t
  refine both p zc (by omega) (by omega) (by omega)
    ((common s).hall.near (duoFrame u.toFrame (by omega) (by omega)) ?_
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.front _ (by omega) (by omega)))
      (fun q=>q.2 (.inl rfl)) (by omega) (by omega))
  intro z q;have :=u.roof _ q.1.1;have :=q.2;unfold D at this
  by_cases n:2*a≤z ∧ z<3*a
  · have :=(u.row _ n.1 n.2).mp q.1.1;omega
  omega

theorem Tilt.special (s : Size a c) (u : Tilt a c h r P) (e:r=h)
    (g:z=a+(h-1) ∨ z=3*a+(h-2)) : Hall.Answer a c (RailForm a c) (cut a c P z) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  rcases g with g|g <;> subst z
  · exact .inr ⟨_,⟨(u.edge e).1,by unfold D;omega⟩,.inl ⟨_,u.turn s e⟩⟩
  refine .inr ⟨a+(h-1),survives (u.front _ (by omega) (by omega)) (by omega) (by omega),
    .inl ⟨h-1,?_⟩⟩
  change Still a c (h-1) (duo a c P (3*a+(h-2)) (a+(h-1)));rw [swapped]
  exact u.turn s e

theorem Tilt.lowMoves (s : Size a c) (u : Tilt a c h r P) (v:i<c-2) (p:P (a+i)) :
    Hall.Answer a c (RailForm a c) (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.pos;have :=u.top;have :=u.low;have :=u.upper;have :=u.odd;have :=u.mode;have :=u.rh
  by_cases z:i=0
  · subst i;exact .inl (u.startMove s)
  by_cases t:i<r ∧ i%2=0
  · by_cases g:i=h-1
    · exact u.special s (by omega) (.inl (by omega))
    exact again (u.front (a+(i-1)) (by omega) (by omega)) (u.front (a+(i-1)+1) (by omega) (by omega))
      (by omega) (by omega) (by omega) (.inr (by omega))
      (.inr ⟨h,_,u.trim s (by omega) (by omega) (by omega) (by omega)⟩)
  have y:=u.short
  apply Or.inl
  have j:U a (cut a c P (a+i)) (c-2)+1=U a P (c-2):=dPop (by omega) (by omega) (by omega) p
  have d:T a (cut a c P (a+i)) (c-2)=T a P i:=by
    unfold T;rw [NearRim.popAdd _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by intro z b e q;have :=q.2;unfold D at this;omega),
      Nat.add_zero,cPop (by omega) (by omega)]
  rw [u.ct s (by omega)] at d
  have last:=survives (a:=a) (c:=c) (x:=a+i) (u.last s) (by omega) (by omega)
  have e:=Guarded.lastH s last
  intro bad
  exact (recursion.mp bad).2 ⟨_,(lowLaw s _ (u.toFrame.keep (by omega)) (c-2) (by omega)).mpr
    ⟨by omega,by omega,.inr ⟨survives (u.col s (i:=0) (by omega)) (by omega) (by omega),
      by omega,e,last⟩⟩⟩

end
end NearPass.Index
