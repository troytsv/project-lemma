import NearLineMiddlePassBurstOdd
import NearLineMiddleAnchorPenSpec
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem corner (s : Size a c) (pr : Pen.Law a c) (f : Wing.Court a c P)
    (l : 1≤j) (h : j<c-2) (o : j%2=1)
    (b : ∀ t, t<a → (P (a+t) ↔ t≠c-1 ∧ t≠c-1+j)) (d : Domino P (3*a) (3*a+(c-3))) :
    Loss a c off P := by
  have := s.width;have := s.offset;have := s.even
  have kk : k a c=a+1-c := rfl
  have stk : Spine.Stock a c P := .inr ⟨c-1,c-1+j,by omega,by omega,by omega,fun _ _ t=>b _ t⟩
  apply f.win s
  · intro i z w e
    have g : Burst a c i P := ⟨f.toFrame,stk,by omega,w,e,
      fun _ l r=>f.before s l r,fun _ l r=>f.row s l (by omega),by
        unfold far;rw [pop0 (by intro t l r p;have := (f.zone _ (by omega) r).mp p.1;omega)]⟩
    apply g.pass s
    rw [show 3*a+(i-1)=3*a+i-1 by omega]
    exact d.punch (by omega) (by omega) (by omega)
  intro i u v
  by_cases g : i<c-3
  · refine refute (y:=2*a-2) ⟨survives (f.right _ (by omega) (by omega)) (by omega) (by omega),
      pr.corner (P:=duo a c P (2*a+i) (2*a-2)) (q:=j) (l:=i) ⟨duoFrame f.toFrame (by omega) (by omega),
        by omega,g,v,l,h,o,?_,?_⟩⟩
    · intro t r
      rw [duoBefore (by omega) (by omega),b _ r];omega
    intro z l
    by_cases y : z<3*a
    · rw [duoEq,f.zone _ l y];unfold D;omega
    apply iff_of_false _ (by omega)
    intro p;have := f.roof _ (by omega) p.1.1;have := p.2;unfold D at this;omega
  let Q := duo a c P (2*a+i) (2*a+(c-2))
  refine refute (y:=2*a+(c-2)) ⟨survives (f.row s (by omega) (by omega)) (by omega) (by omega),
    (packets s).first (h:=c-3) (P:=Q) ?_⟩
  have w : ∀ z, 3*a≤z → Q z → z<3*a+(c-3) := by
    intro z t p;have := f.roof _ t p.1.1;have := p.1.2;unfold D at this;omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,
    stk.same (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    fun _ _ => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (f.left _ (by omega)),?_,?_,?_,?_,by intro t l r;omega,?_⟩
  · intro t r;unfold Q;rw [duoBefore (by omega) (by omega),f.zone _ (by omega) (by omega)];omega
  · intro t r p;have := (f.zone _ (by omega) (by omega)).mp p.1.1;omega
  · unfold far;rw [pop0 (by intro t l r p;have := (f.zone _ (by omega) r).mp p.1.1;omega)]
  · intro z p;by_cases k : 3*a≤z
    · exact w _ k p
    omega
  exact d.copy (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))

#print axioms corner

end
end NearPass.Fold
