import NearLineMiddleFringeBriefBase
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem BriefBoard.shell (s : Size a c) (u : BriefBoard a c P)
    (v : i<c-2) (o : i%2=0) : pair a c P (a+i) (2*a-1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (2*a-1)
  have p:=(u.row (a+i) (by omega) (by omega)).mpr (by omega)
  have q:=(u.row (2*a-1) (by omega) (by omega)).mpr (by omega)
  have row (z) (b:a≤z) (r:z<2*a) : Q z ↔ z≠a+(c-1) ∧ z≠a+i ∧ z≠2*a-1 :=by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ b r]
  have col (z) (b:2*a≤z) : Q z ↔ z<2*a+i := by
    unfold Q;rw [duoEq];unfold D
    by_cases t:z<3*a
    · rw [u.left _ b t];omega
    exact iff_of_false (by rintro ⟨g,h⟩;have :=u.bound _ g;omega) (by omega)
  have e:above a Q+2=above a P:=duoCount p q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c
  have :=u.eb s
  apply both p q (by omega) (by omega) (by omega)
  refine shellLaw s (Table.highRule s) (P:=Q) (y:=i)
    ⟨duoFrame u.toFrame (by omega) (by omega),by omega,o,fun h=>h.1.2 (.inl rfl),
    fun h=>h.2 (.inl rfl),?_,?_,?_,?_,?_,by omega⟩
  · intro z h;by_cases j:2*a≤z
    · exact (col _ j).mp h
    omega
  · intro z b d t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · intro z b d t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · intro z b d t;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  intro z b d t;rw [col _ (by omega),col _ (by omega)];omega

theorem BriefBoard.low (s : Size a c) (u : BriefBoard a c P) (d : i<c-2)
    (p : P (a+i)) : won a c (cut a c P (a+i)) :=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases e:i%2=0
  · have g:=(u.shell s d e).1;exact done g.1 g.2
  have n:U a P (c-2)%2=0:=by unfold U;rw [popfull (by intro z b r;rw [u.row _ b (by omega)];omega)];omega
  have last:=(u.row (2*a-1) (by omega) (by omega)).mpr (by omega)
  apply LowC.hitLow s (lowLaw s) u.toFrame n (by omega) (Guarded.lastH s last)
    last d p ((u.row _ (by omega) (by omega)).mpr (by omega))
    ((u.left _ (by omega) (by omega)).mpr (by omega))
  right;unfold T;rw [popfull (by intro z b r;rw [u.left _ b (by omega)];omega)];omega

#print axioms BriefBoard.shell

end
end NearPass.Index
