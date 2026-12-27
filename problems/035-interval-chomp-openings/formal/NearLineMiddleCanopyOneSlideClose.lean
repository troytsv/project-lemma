import NearLineMiddleCanopyOneSlideB
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Slide.moveC (s : Size a c) (f : Slide a c 1 P)
    (p : P z) (d : 2*a+c≤z) : Answer a c (Slide a c 1) (cut a c P z) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have b := f.bound z p
  have ev : pop P (2*a+c) (3*a-2)%2=0 := by
    have e := f.tail
    have m : pop P (2*a+(c-3)) (2*a+c)+1=2*a+c-(2*a+(c-3)) := by
      apply Spine.missingCount (i:=2*a+(c-2)) (by omega) (by omega)
      intro i q t
      rcases show i=2*a+(c-3) ∨ i=2*a+(c-2) ∨ i=2*a+(c-1) by omega with h|h|h
      · subst i;exact iff_of_true f.left (by omega)
      · subst i;exact iff_of_false f.miss (by omega)
      subst i;exact iff_of_true f.right (by omega)
    rw [NearRim.popAdd _ (j:=2*a+c) (by omega) (by omega)] at e
    omega
  obtain ⟨y,u,v,q,n,_,g⟩ := safeMate (u:=3*a-5) (v:=3*a-4)
    s (by omega) (by omega) (by omega) (by omega) (by omega) ev p d b
  have eq : pop (duo a c P z y) (2*a+(c-3)) (3*a-2)+2=pop P (2*a+(c-3)) (3*a-2) :=
    duoCount p q n.symm (by omega) b (by omega) v (by omega) c
  have := f.tail
  refine .inr ⟨y,survives q n (by omega),⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.hi,f.odd,?_,?_⟩,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.left,fun p=>f.miss p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.right,?_,?_,fun i p=>f.bound _ p.1.1⟩
  · intro i h;change duo a c P z y _ ↔ _;rw [duoSame (by omega) (by omega) (by omega) (by omega)]
    exact f.second i h
  · intro i h;change duo a c P z y _ ↔ _;rw [duoSame (by omega) (by omega) (by omega) (by omega)]
    exact f.front i h
  · change pop (duo a c P z y) (2*a+(c-3)) (3*a-2)%2=0;omega
  intro j h;exact g h.1.1 (f.top j.1.1 h.1.1) h

theorem Slide.loss (s : Size a c) (u : Slide a c 1 P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  apply Anchor.solve (Slide a c 1) _ u
  intro Q f
  refine ⟨fun z p=>by have := f.bound _ p;omega,f.noA s (lowLaw s) (Table.highRule s),?_⟩
  intro z b p
  by_cases e : z<2*a
  · exact .inl (f.moveB s b e p)
  by_cases e : z=2*a
  · subst z;exact .inl (f.first s)
  by_cases e : z<2*a+(c-3)
  · exact .inl (f.earlyC s (lowLaw s) (by omega) e p)
  by_cases d : 2*a+c≤z
  · exact f.moveC s p d
  have w := both f.left f.right (by omega) (by omega) (by omega)
    (Pen.quiet s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s) (f.trim s))
  rcases show z=2*a+(c-3) ∨ z=2*a+(c-2) ∨ z=2*a+(c-1) by omega with r|r|r
  · subst z;exact .inl (done w.1.1 w.1.2)
  · subst z;exact (f.miss p).elim
  subst z;exact .inl (done w.2.1 w.2.2)

#print axioms Slide.loss

end
end NearPass.Index.Single
