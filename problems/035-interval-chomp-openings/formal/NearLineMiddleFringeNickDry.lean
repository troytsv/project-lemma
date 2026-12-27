import NearLineMiddleFringeNickLast
import NearLineMiddleAnchorPenGap
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Nick.dry (s : Size a c) (u : Nick a c l P) (lo:c-2≤i) (t:i≤a-2) (p:P (a+i))
    (dry : ∀ z, P z → 3*a≤z → z<3*a+(i-(c-1))) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+(c-4))
  have h:=(u.row (a+(c-4)) (by omega) (by omega)).mpr (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔
      z≠a+(c-3) ∧ z≠a+(c-1) ∧ z≠a+i ∧ z≠a+(c-4) :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ b t];omega
  have col (z) (b:2*a≤z) : Q z ↔ z<2*a+(c-4) ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq];unfold D
    by_cases d:z<3*a
    · rw [u.left _ b d];omega
    exact iff_of_false (by rintro ⟨w,j⟩;have :=dry _ w (by omega);omega) (by omega)
  have e : above a Q+2=above a P:=duoCount p h (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=(u.counts s).2.1
  have roof : ∀ z,Q z → z<2*a+(c-4):=by
    intro z p;by_cases d:2*a≤z
    · exact ((col _ d).mp p).1
    omega
  apply done (survives h (x:=a+i) (a:=a) (by omega) (by omega))
  by_cases b:i=a-2
  · subst i
    have n:U a Q (c-2)+2=a+(c-2)-a:=Guarded.twoGaps (x:=a+(c-4)) (y:=a+(c-3))
      (by omega) (by omega) (by omega) (by intro z b d;rw [row _ b (by omega)];omega)
    refine Pen.gapGood s (lowLaw s) (Table.highRule s) (common s).hall (P:=Q) (r:=l)
      ⟨⟨duoFrame u.toFrame (by omega) (by omega),fun z p=>by have :=roof _ p;omega,
       by omega,by omega,fun _ _=>(col _ (by omega)).mpr (by omega),?_⟩,
       u.odd,?_,by omega,by omega,(row _ (by omega) (by omega)).mpr (by omega),
       (row _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
    · rw [col _ (by omega)];omega
    · have :T a Q (c-4)+1=2*a+(c-4)-2*a:=Spine.missingCount (i:=2*a+l) (by omega)
        (by omega) (by intro z b d;rw [col _ b];omega)
      unfold T at *
      rw [NearRim.popAdd _ (j:=2*a+(c-4)) (by omega) (by omega),
        pop0 (l:=2*a+(c-4)) (by intro z b d;rw [col _ (by omega)];omega)]
      omega
    · rw [row _ (by omega) (by omega)];omega
    intro j b d _ m
    by_cases t:j=l
    · omega
    exact False.elim (m l (by omega) (by omega) ((row _ (by omega) (by omega)).mpr (by omega)))
  refine Hinge.plainLaw s (lowLaw s) (Table.highRule s) (P:=Q) (r:=l)
    ⟨duoFrame u.toFrame (by omega) (by omega),by omega,u.odd,by omega,
    fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),?_,
    (row _ (by omega) (by omega)).mpr (by omega),
    (row _ (by omega) (by omega)).mpr (by omega),by omega,
    fun _ _=>(col _ (by omega)).mpr (by omega),?_,?_,fun z p=>by have :=roof _ p;omega⟩
  · intro z b d g;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · rw [col _ (by omega)];omega
  intro z b d g;rw [col _ (by omega),col _ (by omega)];omega

end
end NearPass.Index
