import NearLineMiddleAnchorReserveLow
import NearLineMiddleAnchorPenActive
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem law (s : Size a c) : Law a c := by
  intro q P f
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o:=f.odd;have l:=f.lo;have h:=f.hi
  have pr:=Pen.law s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.double s) (Table.origin s)
  apply f.win s (fun _ d t e=>f.lowB s d t e)
  intro i u v
  by_cases g : i<c-3
  · refine refute (y:=2*a-2) ⟨survives (f.right s _ (by omega) (by omega)) (by omega) (by omega),
      pr.corner (P:=duo a c P (2*a+i) (2*a-2)) (q:=q) (l:=i) ⟨duoFrame f.toFrame (by omega) (by omega),
        by omega,g,v,l,h,o,?_,?_⟩⟩
    · intro t r
      rw [duoBefore (by omega) (by omega),f.row _ r];omega
    intro z l
    by_cases y : z<3*a
    · rw [duoEq,f.zone _ l y];unfold D;omega
    apply iff_of_false _ (by omega)
    intro p;have := f.roof _ (by omega) p.1.1;have := p.2;unfold D at this;omega
  refine refute (y:=2*a-1) ⟨survives (f.right s _ (by omega) (by omega)) (by omega) (by omega),
    Index.briefLast s (P:=duo a c P (2*a+i) (2*a-1)) (duoFrame f.toFrame (by omega) (by omega))
      l h o ?_ ?_⟩
  · intro j b;rw [duoBefore (by omega) (by omega),f.row _ b];omega
  intro z b
  by_cases d : z<3*a
  · rw [duoEq,f.zone _ b d];unfold D;omega
  apply iff_of_false _ (by omega)
  intro p;have := f.roof _ (by omega) p.1.1;have := p.2;unfold D at this;omega

#print axioms law
end
end NearPass.Anchor.Reserve
