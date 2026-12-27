import NearLineMiddleFringeTallDeck
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem LiftFour.noLoss (s:Size a c) (cl:FlexCLaw a c) (f:LiftFour a c P)
    (e:pop P (3*a+1) (3*a+(c-2))%2=0) : ¬Loss a c off P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  intro loss
  have ns:¬Bad a c P:=fun b=>badWin s f.toFlex b loss
  have eq:∀ x,3*a<x → x<3*a+(c-2) → (cut a c P (4*a-5) x ↔ P x):=
    fun x l d=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩
  apply (recursion.mp loss).2
  refine ⟨4*a-5,f.tip,fourQuiet s cl (f.dropTop s) (survives f.x (by omega) (by omega))
    (by rw [popEq (Q:=P) (fun x l d=>eq _ (by omega) d)];exact e) (noBadAt s eq ns) ?_⟩
  intro t l d o p
  have m:cut a c P (a+t)=cut a c (cut a c P (4*a-5)) (a+t):=by
    funext z;apply propext
    refine ⟨fun q=>⟨⟨q.1,?_⟩,q.2⟩,fun q=>⟨q.1.1,q.2⟩⟩
    have :=q.2;unfold D at *;omega
  exact (recursion.mp loss).2 ⟨_,p.1.1,by rw [m];exact p.2⟩

theorem LiftFour.high (s:Size a c) (cl:FlexCLaw a c) (f:LiftFour a c P)
    (e:pop P (3*a+1) (3*a+(c-2))%2=1) (ns:¬Bad a c P) (b:3*a≤z) :
    Quiet a c P z:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  intro w
  have d:z≠3*a:=fun h=>f.gap (h ▸ w.1)
  have n:z≠3*a+(c-2):=fun h=>f.pin (h ▸ w.1)
  by_cases l:z<3*a+(c-2)
  · have k:pop (cut a c P z) (3*a+1) (3*a+(c-2))+1=pop P (3*a+1) (3*a+(c-2)):=
      dPop (by omega) (by omega) l w.1
    exact (f.dropD s (by omega) l).noLoss s cl (by omega) w.2
  by_cases g:z=4*a-5
  · subst z;exact refute (f.endPair s (dryLaw s cl) e ns).1 w
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
  have :=f.noD s w.1 b (f.roof _ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤i) (by omega) (by omega)
  exact refute m.2 w

theorem LiftFour.near (s:Size a c) (f:LiftFour a c P) (d:t<c-2) :
    Quiet a c P (2*a+t):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases o:t%2=0
  · exact f.shallow s d (.inl o)
  by_cases m:t=c-3
  · subst t;exact smallEnd s f.toCore f.y f.z
  exact refute (f.pen s (pen s) (by omega) (by omega) f.z (fun _ _=>by
    rw [show 3*a+(a-4)-1=4*a-5 by omega];exact f.tip))

theorem LiftFour.loss (s:Size a c) (cl:FlexCLaw a c) (f:LiftFour a c P)
    (e:pop P (3*a+1) (3*a+(c-2))%2=1) (ns:¬Bad a c P)
    (low:∀ t,2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t)) :
    Loss a c off P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply recursion.mpr;refine ⟨id,?_⟩
  rintro ⟨z,w⟩
  by_cases j:z<2*a
  · exact f.noB s low (fun p=>False.elim (p f.x))
      (fun _ l h n=>flankLaw s f.toFlex ns (by omega) (by omega) n)
      (lastAny s f.toCore f.roof (fun p=>False.elim (f.z p))) j w
  by_cases b:z<3*a
  · by_cases x:z=3*a-1
    · subst z;exact refute (f.endPair s (dryLaw s cl) e ns).2 w
    have y:z<3*a-3:=by
      have : z≠3*a-3 := fun h=>f.z (h ▸ w.1)
      have : z≠3*a-2 := fun h=>f.y (h ▸ w.1)
      omega
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    have := (f.fullC _ (by omega) y).mp w.1
    by_cases h : d<c-2
    · exact f.near s h w
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤d) (by omega) (by omega)
    exact refute g.2 w
  exact f.high s cl e ns (by omega) w
#print axioms LiftFour.loss

end
end NearPass.Index
