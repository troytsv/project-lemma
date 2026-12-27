import NearLineMiddleHingeOddPlain
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem shiftedPairs (s : Size a c) (f : Shifted a c P) :
    pairs P (2*a+k a c+1) (3*a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  intro i b d e
  by_cases g : i<3*a-4
  · exact f.block _ b g e
  by_cases v : i=3*a-4
  · rw [v,show 3*a-4+1=3*a-3 by omega]
    exact iff_of_false f.empty f.next
  rw [show i=3*a-2 by omega,show 3*a-2+1=3*a-1 by omega]
  exact f.last

theorem spaced (s : Size a c) (h : Split a c 1 P) (f : Shifted a c P)
    (l : k a c≤i) (d : i<a)
    (e : F a c (duo a c P (a+i) (2*a))%2=0) :
    Avoid a c (duo a c P (a+i) (2*a)) 1 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (2*a)
  intro t b r u v
  have same (z) (b : 2*a<z) (d : z<2*a+i) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have o : t%2=1 := by
    by_cases o : t%2=1
    · exact o
    have p : pop Q (2*a) (2*a+2)=0 := by
      apply pop0;intro z l d v
      have := v.2;unfold D at this
      exact h.gap (by rw [show 2*a+1=z by omega];exact v.1.1)
    have y : pop Q (2*a+2) (2*a+t)%2=0 := by
      rw [popEq (Q:=P) (fun _ _ _ =>same _ (by omega) (by omega))]
      exact (h.cp.sub (by omega) (by omega) (by omega)).even (by omega)
    change pop Q (2*a) (2*a+t)%2=1 at u
    rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),p] at u
    omega
  have j : 2*a+k a c+t < 2*a+i := by
    obtain ⟨z,d,r,p⟩:=popPoint (show pop Q (2*a+k a c+t) (3*a)≠0 by
      change V a c (duo a c P (a+i) (2*a)) t≠0;omega)
    have :=p.1.2;unfold D at this;omega
  change pop Q (2*a+k a c+t) (3*a)%2=1 at v
  change pop Q (2*a+k a c) (3*a)%2=0 at e
  rw [Gap.add _ (j:=2*a+k a c+t) (by omega) (by omega),
    Gap.add _ (j:=2*a+k a c+1) (r:=2*a+k a c+t) (by omega) (by omega),
    pop0 (r:=2*a+k a c+1) (by
      intro z l d p;rw [show z=2*a+k a c by omega] at p;exact f.zero p.1.1),
    popEq (Q:=P) (l:=2*a+k a c+1) (r:=2*a+k a c+t)
      (fun _ _ _ =>same _ (by omega) (by omega))] at e
  have :=((shiftedPairs s f).sub (i:=2*a+k a c+1) (j:=2*a+k a c+t)
    (by omega) (by omega) (by omega)).even (by omega)
  omega

theorem spread (s : Size a c) (h : Split a c r P) (f : Scatter a c r P)
    (v : Left a c P i) (q : Right a c P j) : i<j := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  obtain ⟨x,b,m⟩:=f.absent
  have :=v.1;have :=q.1
  have n : i<x := by
    by_cases t : i<x
    · exact t
    exact (m (Hall.forced s h.toFrame v.2 (by omega) (by omega) (by omega) (by omega))).elim
  by_cases z : i<j
  · exact z
  exact (m (Hall.forced s h.toFrame q.2 (by omega) (by omega) (by omega) (by omega))).elim

#print axioms spaced

end
end NearPass.Hinge.OddFar
