import NearLineMiddleFringeIsleSpec
import NearLineMiddlePassIsleKinds
import NearLineMiddleSwitchMaskRows
import NearLineMiddleAnchorGapWide
import NearLineMiddleProtectedClose
import NearLineMiddleAnchorGapThird
import NearLineMiddlePassDoubleCount
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem H6.early (s:Size a c) (f:H6 a c i u t P) (l:2≤x) (v:x<c-2) (e:x%2=0) :
    Quiet a c P (a+x):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
  have ll:=lowLaw s;have hl:=Table.highRule s;have hh:=(common s).hall
  have sl:=Table.shortRule s;have pl:=Table.prot s;have tl:TwoRowsLaw a c:=Table.double s;have ol:=Table.origin s
  apply actRow s (Anchor.Gap.wideLaw s ll hl hh sl pl tl ol (extendedE s ll hl hh))
    (Anchor.Gap.thirdOdd s ll hl hh sl pl tl ol) f.toCore l v e
  have d:Trace P (3*a) (3*a+u) 1:=shiftOnly (by omega) (by omega) f.gap f.before
  by_cases b:x≤u+1
  · exact .left ((shiftOnly (by omega) (by omega) f.gap
      (f.before.sub (Nat.le_refl _) (by omega) rfl)).weaken (by omega))
  have p:P (3*a+u):=(f.tail _ (by omega) (by omega)).mpr (by omega)
  have g:¬P (3*a+(u+1)):=by rw [f.tail _ (by omega) (by omega)];omega
  by_cases h:x=u+3
  · exact Returns.right (u:=u) (.inr (by omega)) (d.weaken (by omega)) p
      ((f.tail _ (by omega) (by omega)).mpr (by omega))
      (fun z b l=>by rw [show z=3*a+(u+1) by omega];exact g)
  exact Returns.split (h:=u+2) (by omega) (by omega) (by omega)
    (by rw [show u+2-2=u by omega];exact d) (by rw [show u+2-2=u by omega];exact p)
    (by rw [show u+2-1=u+1 by omega];exact g)

theorem H6.notBad (s:Size a c) (f:H6 a c i u t P):¬Bad a c P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
  rintro ⟨q,v,d,e,j,l,w,_,g⟩
  by_cases b:q<u
  · have eq:=f.before (3*a+q) (by omega) (by omega) (by omega)
    rcases g with m|⟨_,m⟩
    all_goals rw [m _ (by omega) (by omega),m _ (by omega) (by omega)] at eq;omega
  have eq:∀ z,3*a+q≤z → z<3*a+v → (P z ↔ z≠3*a+(u+1) ∧ z≠3*a+t):=
    fun z l h=>f.tail _ (by omega) (by omega)
  rcases g with m|⟨_,m⟩
  · have p:=(eq (3*a+q) (by omega) (by omega)).symm.trans (m _ (by omega) (by omega))
    have q:=(eq (3*a+v-1) (by omega) (by omega)).symm.trans (m _ (by omega) (by omega))
    omega
  have p:=(eq (3*a+q+1) (by omega) (by omega)).symm.trans (m _ (by omega) (by omega))
  have q:=(eq (3*a+q+2) (by omega) (by omega)).symm.trans (m _ (by omega) (by omega))
  omega

theorem H6.oddWeight (s:Size a c) (f:H6 a c i u t P):weight a c P%2=1:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.oddU;have :=f.sep;obtain ⟨o,hi⟩:=f.inner
  have j:=f.before.even (by omega)
  have w:=shortTwo (i:=3*a+u) (j:=3*a+(c-2)) (l:=3*a+(u+1)) (r:=3*a+t) (by omega)
    (by omega) (by omega) f.tail
  unfold weight
  rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),pop0 (r:=3*a+1) (by
    intro z l d;rw [show z=3*a by omega];exact f.gap),Gap.add _ (j:=3*a+u) (by omega) (by omega)]
  omega
#print axioms H6.early

end
end NearPass.Index
