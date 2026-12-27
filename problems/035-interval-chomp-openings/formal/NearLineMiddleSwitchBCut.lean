import NearLineMiddleSwitchTransfer
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Case.attackB (s : Size a c) (u : Case a c q v x P) (w : v=q+3)
    (d : ∀ z,3*a≤z → z<3*a+v → (P z ↔ z=3*a+q))
    (l : a≤y) (r : y<2*a) (p : P y) : ¬Loss a c off (cut a c P y) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.lower;have :=u.upper
  have f:=u.replace s w
  have j : substitute a v P y:=.inl ⟨p,by omega⟩
  by_cases g : y≤a+q ∨ a+2*(c-1)≤y
  · rw [u.same s r g]
    exact fun h=>(recursion.mp ((spine s).second f)).2 ⟨_,j,h⟩
  by_cases m : y=a+(v-1)
  · subst y;exact fun h=>(recursion.mp h).2 ⟨_,(u.special s w d).1⟩
  by_cases h : y<a+(c-2)
  · have e:=(u.row (a+2*(c-1)) (by omega) (by omega)).mpr (by omega)
    have z:= (u.row _ l r).mp p
    have t : min v (y-a)%2=0:=by omega
    have k' := f.toCore s (x:=min v (y-a)) (j:=a+2*(c-1)) (by omega) h j
      (.inl ⟨e,by omega⟩) (.inl rfl) (by omega) (by omega) t (by omega)
      (by omega) t (by
        by_cases b : y<a+v
        · exact .inl (by omega)
        exact .inr (by rw [show min v (y-a)=v by omega];exact f.gap))
    have win:=Anchor.anchor s (lowLaw s) (common s).high (common s).hall k'
    refine done (survives e (by omega) (by omega)) ?_
    change Loss a c off (duo a c P y (a+2*(c-1)))
    rw [Mid.swap] at win ⊢
    unfold duo;rw [u.same s (by omega) (.inr (Nat.le_refl _))]
    exact win
  have k' := f.toSep s (by omega) (by omega) j
  have win:=Anchor.separated s (lowLaw s) (common s).high (common s).hall k'
  have e:=(u.row (2*a-1) (by omega) (by omega)).mpr (by omega)
  refine done (survives e (by omega) (by omega)) ?_
  change Loss a c off (duo a c P y (2*a-1))
  rw [Mid.swap] at win ⊢
  unfold duo;rw [u.same s (by omega) (.inr (by omega))]
  exact win

#print axioms Case.attackB
end
end NearPass.Switch
