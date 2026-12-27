import NearLineMiddleProtectedRow
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem cutOdd (s : Size a c) (pl : ProtectedLaw a c) (u : Shield a c j l P)
    (v : i<l) (o : i%2=1) : ¬Loss a c off (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset;have := s.even;have := u.start;have := u.stop;have := u.le
  let Q := duo a c P (2*a+i) (a+(c-2))
  have p := u.before v
  have q := u.low (i:=c-2) (by omega) (by omega)
  apply done (survives q (by omega) (by omega))
  have row : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+j ∧ z≠a+(c-2)) := by
    intro z l h; unfold Q;rw [duoBefore (by omega) (by omega),u.line l h];omega
  have bd : ∀ z, Q z → z<2*a+(c-2) := by
    intro z r; have := u.bound z r.1.1; have := r.2;unfold D at this;omega
  refine pl.odd (P:=Q) (duoFrame u.toFrame (by omega) (by omega)) bd
    (by omega) (by omega) o ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y t;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.before (by omega))
  · intro r;exact r.1.2 (.inl rfl)
  · have eq : T a Q a=T a (cut a c P (2*a+i)) (c-2) := by
      unfold T;rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
        pop0 (l:=2*a+(c-2)) (by intro z j k r;have := bd _ r;omega),Nat.add_zero]
      unfold Q duo;exact cPop (by omega) (by omega)
    have := (u.parity s).1
    have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+(c-2)) (by omega) (by omega) (by omega) p
    unfold T at *;omega
  · have := u.total s;have := s.odd
    have := twoGaps (P:=Q) (l:=a) (r:=2*a) (x:=a+(c-2)) (y:=a+j)
      (by omega) (by omega) (by omega) (fun z h v => (row z h v).trans and_comm)
    unfold above;omega
  · unfold U;rw [popfull (by intro z l h;exact (row z l (by omega)).mpr (by omega))];omega
  · exact (row _ (by omega) (by omega)).mpr (by omega)
  · exact (row _ (by omega) (by omega)).mpr (by omega)
  intro y b t r h
  have := h i (by omega)
  by_cases d : i<y
  · exact False.elim (this d ((row _ (by omega) (by omega)).mpr (by omega)))
  omega

#print axioms cutOdd
end
end NearPass.Guarded.Shield
