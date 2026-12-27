import EdgePassSix
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem highStay (s : Size a c) (l : a+c+1≤x) (k : ¬High a c x) :
    hCount a c (cut a c P x)=hCount a c P := by
  have := s.width; have := s.offset
  unfold High at k
  exact cPop (by omega) (by omega)

theorem six (s : Size a c) (u : Six a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (show bounded P from ⟨3*a,by intro x p; have t:=u.zone x p; unfold plain Jay High at t; omega⟩) u
  intro Q v
  refine ⟨v.toFrame.safe s,?_⟩
  intro x p
  rcases v.zone x p with z|z|z
  · by_cases k : pin a x
    · exact v.toFrame.pinExit s p k
    unfold pin at k; unfold plain at z
    by_cases i : x<c+1
    · exact v.toLayer.answerA s (by omega) i p
    by_cases r : x<a+4-2*c
    · exact sixO s v ⟨by omega,r⟩ p
    exact sixB s v (by omega) (by omega) p
  · obtain ⟨y,⟨i,j⟩,d,e⟩ := restoreJay s z p v.j
    unfold Jay at z
    refine .inr ⟨_,d,.inl ⟨v.toLayer.after ((v.toFrame.stay s (by omega)).stay s (by omega)),e,?_⟩⟩
    rw [highStay s (by omega) (by unfold High; omega),highStay s (by omega) (by unfold High; omega)]
    exact v.e
  obtain ⟨l,r⟩ := z
  have h : hCount a c (cut a c Q x)+1=hCount a c Q := dPop (by omega) l r p
  have := v.e
  obtain ⟨y,i,j,d⟩ := popPoint (show hCount a c (cut a c Q x)≠0 by omega)
  have g : hCount a c (cut a c (cut a c Q x) y)+1=hCount a c (cut a c Q x) := dPop (by omega) i j d
  refine .inr ⟨_,d,.inl ⟨v.toLayer.after ((v.toFrame.stay s (by omega)).stay s (by omega)),?_,by omega⟩⟩
  rw [jayStay s (by omega) (by unfold Jay; omega),jayStay s (by omega) (by unfold Jay; omega)]
  exact v.j

#print axioms six
end
end EdgePass
