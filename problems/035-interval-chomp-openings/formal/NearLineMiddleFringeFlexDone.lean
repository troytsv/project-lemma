import NearLineMiddleFringeFlexCut
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Reserve Switch Flex
theorem flexEarly (s:Size a c):FlexEarly a c:=by
  intro P i t f last gap bad count low v e
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have m : ∀ z, 2*a≤z → z<2*a+t → P z := fun _ j r=>f.before s j (by omega)
  by_cases ev:Anchor.far a c (cut a c P (a+t))%2=0
  · obtain ⟨u,b,d,p,r,tail⟩:=noSwitch s (q:=1) bad (by omega) (by omega) rfl count
    have h:Run P (3*a) (3*a+u):=runEarlier r (by omega)
      (fun z l g=>by rw [show z=3*a by omega];exact gap) (fun _ _ _=>Iff.rfl)
    by_cases l:t-1≤u
    · obtain ⟨_,tr⟩:=h
      rcases tr.trim (i:=3*a+(t-1)) (by omega) (by omega) with y|⟨j,_,_,_,_,q,g,w⟩
      · exact enterCut s f last low v e ev (r:=t-1) (x:=a+(t-1)) (by omega)
          (.inl (by omega)) (.inl ⟨by omega,rfl⟩) ⟨_,y⟩ (by intros;omega)
      rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at q g
      exact enterCut s f last low v e ev (r:=t) (x:=3*a+(t-1)) (u:=t-2) (by omega)
        (.inr ⟨rfl,rfl,w⟩) (.inr ⟨by omega,by omega,by omega,g⟩) ⟨_,q⟩ (by intros;omega)
    rcases tail with h'|⟨o,d,n,w⟩
    · omega
    by_cases j:t=u+3
    · exact enterCut s f last low v e ev (r:=t) (x:=3*a+(t-1)) (u:=u) (by omega)
        (.inr ⟨rfl,rfl,by rw [show t-1=u+2 by omega];exact w⟩)
        (.inr ⟨by omega,by omega,by omega,p⟩) h
        (fun z b d g=>by rw [show z=3*a+(u+1) by omega];exact n)
    exact enterCut s f last low v e ev (r:=u+2) (x:=a+(u+2)) (u:=u) (by omega)
      (.inl (by omega)) (.inr ⟨by omega,by omega,by omega,p⟩) h
      (fun z b d g=>by rw [show z=3*a+(u+1) by omega];exact n)
  exact Fold.oddTail s f.toFrame f.fullB (m _ (by omega) (by omega)) (m _ (by omega) (by omega)) low
    (by omega) (by rw [Fold.tally s (by omega) m];omega)

#print axioms flexEarly

end
end NearPass.Index
