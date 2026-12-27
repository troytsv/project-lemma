import NearLineMiddleCanopyOneSlideBase
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Anchor.Pen

theorem Slide.erased (s : Size a c) (f : Slide a c l P) (d : a≤z) (v : z≤a+(c-3)) :
    cut a c P z=cut a c (duo a c P (2*a+(c-3)) (2*a+(c-1))) z := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  funext i;apply propext;unfold cut
  constructor
  · rintro ⟨p,h⟩
    have :=f.bound _ p
    exact ⟨(duoBefore (by omega) (by omega)).mpr ⟨p,by unfold D at h;omega⟩,h⟩
  exact fun h=>⟨h.1.1.1,h.2⟩

theorem Slide.third (s : Size a c) (f : Slide a c 1 P) :
    Point a c (duo a c P (2*a-3) (a+c)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_⟩
  · intro z b r;rw [duoBefore (by omega) (by omega),f.row b r];omega
  intro z b
  rw [duoEq];unfold D
  have g : z<2*a+c → (P z ↔ z≠2*a+1 ∧ z≠2*a+(c-2)) := by
    intro r
    by_cases h : z<2*a+(c-3)
    · rw [f.atC b h];omega
    rcases show z=2*a+(c-3) ∨ z=2*a+(c-2) ∨ z=2*a+(c-1) by omega with e|e|e
    · subst z;exact iff_of_true f.left (by omega)
    · subst z;exact iff_of_false f.miss (by omega)
    subst z;exact iff_of_true f.right (by omega)
  by_cases h : z<2*a+c
  · rw [g h];omega
  exact iff_of_false (by rintro ⟨p,t⟩;have :=f.bound _ p;omega) (by omega)

theorem Slide.moveB (s : Size a c) (f : Slide a c 1 P)
    (b : a≤z) (r : z<2*a) (p : P z) : won a c (cut a c P z) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=(f.row b r).mp p
  by_cases v : z≤a+(c-3)
  · rw [f.erased s b v]
    exact fun g=>(recursion.mp (Pen.quiet s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s) (f.trim s))).2
      ⟨z,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p,g⟩
  by_cases u : z=2*a-1
  · subst z
    exact f.finalB s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
  by_cases t : z=2*a-3
  · subst z;exact done (survives (f.get (z:=a+c) (by omega) (by omega) (by omega))
      (by omega) (by omega)) ((f.third s).loss s)
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le b
  apply done (survives (f.get (z:=a+(c-5)) (by omega) (by omega) (by omega)) (by omega) (by omega))
  change Loss a c off (duo a c P (a+y) (a+(c-5)))
  apply Pen.small s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s) (Table.double s) (Table.origin s)
    (l:=1) (m:=c-5) (y:=y)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,?_,?_⟩
  · intro i b d;rw [duoBefore (by omega) (by omega),f.row b d];omega
  intro i b;rw [duoEq];unfold D
  by_cases h:i<2*a+(c-5)
  · rw [f.atC b (by omega)];omega
  exact iff_of_false (by rintro ⟨p,t⟩;have :=f.bound _ p;omega) (by omega)

#print axioms Slide.moveB

end
end NearPass.Index.Single
