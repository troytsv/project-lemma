import NearLineMiddlePassIsleKinds
import NearLineMiddlePassFlexBad
import NearLineMiddleAnchorReserve
import NearLineMiddleFlexCJoin
import NearLineMiddleFringeFlexDone
import NearLineMiddleSwitchMaskRows
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem runLaw (s : Size a c) (wl : Switch.WideLaw a c) (ox : Switch.OddExit a c) : RunLaw a c := by
  rintro P i t f l v e ⟨h,b,m⟩
  apply actRow s wl ox f l v e
  rcases m.trim (i:=3*a+(t-1)) (by omega) (by omega) with q|⟨d,j,r,w,z,u,p,q⟩
  · exact .left q
  rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at u p
  exact .right (.inl rfl) (u.weaken (by omega)) p q (by intros;omega)

theorem flankLaw (s : Size a c) : FlankLaw a c := flank s (Anchor.Reserve.law s)

theorem dryLaw (s : Size a c) (cl : FlexCLaw a c) : DryLaw a c := by
  intro P i f wide x odd ns
  have :=s.width;have :=s.offset;have :=s.even;have :=f.hi
  have fl : FlankLaw a c := flankLaw s
  have step : ∀ {t},t<c-2 → P (3*a+t) → pair a c P (a+(c-2)) (3*a+t) := by
    intro t j h
    apply f.stepD s (by omega) (by omega) (by omega) (fun _=>x) (by omega) j h
    refine .inl ⟨j,?_,.inl rfl⟩
    unfold LowParity
    rw [show 3*a+(c-2-(c-1))=3*a by omega,Gap.add _ (j:=3*a+1) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z j h p;exact f.origin ((show z=3*a by omega) ▸ p))]
    omega
  obtain ⟨z,j,u,p,_⟩:=popMin (P:=P) (l:=3*a+1) (r:=3*a+(c-2)) (by omega)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤z by omega)
  have t : d<c-2 := by omega
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨z,w⟩
  by_cases j : z<2*a
  · exact f.noB s (fun _ l h n=>flexEarly s f.toCore x f.origin ns odd l h n) (fun _=>refute (step t p).1)
      (fun _ l h n=>fl ⟨f.toCore,wide,f.pin,f.roof⟩ ns (by omega) (by omega) n) (lastAny s f.toCore f.roof
        (fun p=>False.elim (f.blank p))) j w
  by_cases b : z<3*a
  · have y : z<3*a-3 := by
      have : z≠3*a-3 := fun h=>f.blank (h ▸ w.1)
      have : z≠3*a-2 := fun h=>f.noneY (h ▸ w.1)
      have : z≠3*a-1 := fun h=>x (h ▸ w.1)
      omega
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    have := (f.fullC _ (by omega) y).mp w.1
    by_cases h : d<c-2
    · exact cl f wide ns (.inl ⟨x,odd⟩) h w
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤d) (by omega) (by omega)
    exact refute g.2 w
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  by_cases h : d<c-2
  · exact refute (step h w.1).2 w
  by_cases g : d=c-2
  · subst d;exact f.pin w.1
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  have : i=a-4 → 3*a+d≠4*a-5 := fun h e=>f.tip h (e ▸ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w


#print axioms dryLaw
#print axioms runLaw

end
end NearPass.Index
