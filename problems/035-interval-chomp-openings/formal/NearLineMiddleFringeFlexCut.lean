import NearLineMiddleFringeFlexEnter
import NearLineMiddleFringeFlexSpec
import NearLineMiddlePassBurstOdd
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem enterCut (s:Size a c) (f:Fold.Core a c i P) (last:¬P (3*a-1))
    (low:2≤t) (v:t<c-2) (e:t%2=0) (ev:F a c (cut a c P (a+t))%2=0)
    (n:1≤r) (j:r<t ∧ r%2=1 ∧ x=a+r ∨ r=t ∧ x=3*a+(t-1) ∧ P x)
    (mode:t=r+1 ∧ u=r ∨ t≠r+1 ∧ u+2≤r ∧ r≤u+3 ∧ P (3*a+u))
    (run:Run P (3*a) (3*a+u))
    (blank:∀ z,3*a+u<z → z<3*a+r → z≠x → ¬P z) : Quiet a c P (a+t):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+t) x
  have p:cut a c P (a+t) x:=by
    rcases j with g|⟨_,_,p⟩
    · exact survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega)
    exact ⟨p,by unfold D;omega⟩
  have roof:∀ z,Q z → z<3*a+r:=by
    intro z p;have b:=p.1.2;have :=p.2;unfold D at b this;omega
  have fr:∀ z,2*a+k a c≤z → z<3*a → cut a c P (a+t) z → 2*a+k a c+t≤z ∧ z<3*a-1:=by
    intro z d v p
    have u:z≠3*a-1:=fun q=>last (q ▸ p.1)
    have :=p.2;unfold D at this;omega
  have ev':F a c Q%2=0:=by
    unfold F;rw [popEq (Q:=cut a c P (a+t)) (fun z b h=>by
      refine ⟨And.left,fun p=>⟨p,?_⟩⟩;have :=fr _ b h p;unfold D;omega)]
    exact ev
  have keep:∀ z,3*a≤z → z<3*a+r → z≠x → (Q z ↔ P z):=by
    intro z b d m;dsimp [Q];rw [duoEq];exact and_iff_left (by unfold D;omega)
  have w:Loss a c off Q:=by
    apply arcLoss s
    refine ⟨r,u,arcEntry s (P:=Q) (duoFrame f.toFrame (by omega) (by omega))
      n (by omega) (by omega) v e ?_ ?_ (fun z b d p=>fr z b d p.1) roof ev' ?_ ?_ ?_⟩
    · intro k v;dsimp [Q]
      rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
    · intro z l d;dsimp [Q]
      rw [duoEq]
      refine ⟨fun p=>by have :=p.2;unfold D at this;omega,fun h=>⟨f.before s l (by omega),?_⟩⟩
      unfold D;omega
    · rcases mode with m|⟨b,w,q,p⟩
      · exact .inl m
      exact .inr ⟨b,w,q,(keep _ (by omega) (by omega) (by omega)).mpr p⟩
    · exact fun z b p=>blank z b (roof _ p) (fun h=>p.2 (.inl h.symm)) p.1.1
    exact runEq run (fun z b d=>keep z b (by omega) (by omega))
  exact fun g=>Hall.done p w g.2

end Flex
end
end NearPass.Index
