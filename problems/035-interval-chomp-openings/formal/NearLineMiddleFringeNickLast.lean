import NearLineMiddleFringeNickSmall
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Nick.last (s : Size a c) (u : Nick a c l P) : won a c (cut a c P (2*a-1)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (2*a-1) (a+(l+1))
  have h:=(u.row (a+(l+1)) (by omega) (by omega)).mpr (by omega)
  have p:=(u.row (2*a-1) (by omega) (by omega)).mpr (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔
      z≠a+(c-3) ∧ z≠a+(c-1) ∧ z≠2*a-1 ∧ z≠a+(l+1) :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ b t];omega
  have col (z) (b:2*a≤z) : Q z ↔ z<2*a+l :=by
    unfold Q;rw [duoEq];unfold D
    by_cases d:z<3*a
    · rw [u.left _ b d];omega
    exact iff_of_false (by rintro ⟨w,j⟩;have :=u.bound _ w;omega) (by omega)
  have e : above a Q+2=above a P:=duoCount p h (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=(u.counts s).2.1
  apply done (survives h (x:=2*a-1) (a:=a) (by omega) (by omega))
  apply Pen.ret s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
    (P:=Q) (b:=l) (w:=l+2)
  refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,u.odd,by omega,by omega,by omega,
    fun q=>q.1.2 (.inl rfl), (row _ (by omega) (by omega)).mpr (by omega),
    (col _ (by omega)).mpr (by omega),(row _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,?_,?_,?_⟩
  · intro z p;by_cases d:2*a≤z
    · have :=(col _ d).mp p;omega
    omega
  · intro z b v o;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · have : U a Q (l+2)+1=a+(l+2)-a:=Spine.missingCount (i:=a+(l+1)) (by omega) (by omega)
      (by intro z b d;rw [row _ b (by omega)];omega)
    omega
  · have : H a c Q (l+2)+1=2*a-(a+k a c+(l+2)):=Spine.missingCount (i:=2*a-1)
      (by omega) (by omega) (by intro z b d;rw [row _ (by omega) d];omega)
    omega
  · intro j b d t
    by_cases v:j<l
    · unfold T at t;rw [popfull (by intro z g h;rw [col _ g];omega)] at t
      exact ⟨by omega,by omega,(col _ (by omega)).mpr (by omega),(col _ (by omega)).mpr (by omega),
        by omega,.inl ⟨v,by omega⟩⟩
    unfold T at t;rw [NearRim.popAdd _ (j:=2*a+l) (by omega) (by omega),
      popfull (by intro z g h;rw [col _ g];omega),
      pop0 (l:=2*a+l) (by intro z g h;rw [col _ (by omega)];omega)] at t
    omega
  · unfold F;rw [pop0 (by intro z b d;rw [col _ (by omega)];omega)]
  intro j b y i g;have :=(col _ (by omega)).mp g.2;omega

end
end NearPass.Index
