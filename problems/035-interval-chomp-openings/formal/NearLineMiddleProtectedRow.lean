import NearLineMiddleProtectedWide
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem blockB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (pl : ProtectedLaw a c)
    (u : Shield a c j l P) (hi : i<a) (p : P (a+i)) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset;have := s.even; have := u.start; have := u.stop;have := u.pos
  by_cases pen : i=a-2
  · rw [show a+i=2*a-2 by omega];exact u.penult s ll
  by_cases neq : i=c-2
  · subst i
    have w := (u.row (a-1) (by omega)).mpr (by omega)
    exact done (survives w (by omega) (by omega))
      (by change Loss a c off (duo a c P (a+(c-2)) (a+(a-1)));rw [swapped]
          exact u.pairWithP s pl (by omega) w (by omega) (by omega) (by omega))
  by_cases small : i<c-2
  · by_cases o : T a P i%2=1
    · have v : 0<i := by
        by_cases d : i=0
        · rw [u.prefixC (by omega)] at o;omega
        omega
      exact u.smallOdd s ll small v o
    by_cases d : i≤l
    · rw [u.prefixC d] at o;exact u.pairLow s ll hl small d (by omega)
    have odd : i%2=1 := by
      by_cases e : c-4<i
      · rw [show i=c-3 by omega] at o;exact False.elim (o (u.parity s).2)
      have := cutCount (P:=P) (l:=2*a) (r:=2*a+i) (x:=2*a+l) (by omega) (by omega)
        (by intro z v h;obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le v;rw [u.short _ (by omega)];omega)
      unfold T at o; omega
    exact done (survives (u.low (i:=c-2) (by omega) (by omega)) (by omega) (by omega))
      (u.pairWithP s pl hi p neq pen (fun _ => ⟨by omega,odd,by omega⟩))
  exact done (survives (u.low (i:=c-2) (by omega) (by omega)) (by omega) (by omega))
    (u.pairWithP s pl hi p neq pen (by omega))

#print axioms blockB
end
end NearPass.Guarded.Shield
