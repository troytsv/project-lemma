import FanFifthLevee
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem Levee.quiet (s : Bounds a c k m) (w : Levee a c k m 0 P)
    (n : P (2*a+(k+m))) (h : P (4*a) ↔ P (3*a+(k+(m-1))))
    (d : pop P (3*a+2) (3*a+(m-3)+1)%2=0) : Loss a c off P := by
  refine w.use s (calm (ink P (4*a))) (calmOk _) rfl rfl ?_ ?_
  · split <;> simp [calm]
  intro r b;obtain rfl:r=7:=by simp [rim] at b;omega
  have z:ink P (4*a)=ink P (3*a+(k+(m-1))) := Bool.eq_iff_iff.mpr (by rw [onB,onB,h])
  unfold face;rw [d,onB.mpr n,z];cases ink P (3*a+(k+(m-1))) <;> decide +kernel

theorem Levee.high (s : Bounds a c k m) (w : Levee a c k m 1 P)
    (n : P (2*a+(k+m))) (h : P (3*a+(k+(m-1)))) (a0:¬P (4*a))
    (d : pop P (3*a+2) (3*a+(m-3)+1)%2=0) : Loss a c off P := by
  refine w.use s crest crestOk rfl (offB.mpr a0).symm ?_ ?_
  · split <;> simp [crest]
  intro r b;have z:r=15 ∨ r=16:=by simp [rim] at b;omega
  unfold face;rw [d,onB.mpr n,onB.mpr h];rcases z with rfl|rfl <;> decide +kernel

theorem Levee.low (s : Bounds a c k m) (w : Levee a c k m 1 P)
    (n : ¬P (2*a+(k+m))) (h : ¬P (3*a+(k+(m-1)))) (a0:¬P (4*a)) (q2:P (3*a+2))
    (d : pop P (3*a+2) (3*a+(m-3)+1)%2=0) : Loss a c off P := by
  refine w.use s inland inlandOk rfl (offB.mpr a0).symm ?_ ?_
  · rw [onB.mpr q2];decide
  intro r b;have z:r=15 ∨ r=16:=by simp [rim] at b;omega
  unfold face;rw [d,offB.mpr n,offB.mpr h];rcases z with rfl|rfl <;> decide +kernel

theorem Levee.small (s : Bounds a c k m) (w : Levee a c k m 1 P)
    (n : P (2*a+(k+m))) (h : P (4*a) ↔ P (3*a+(k+(m-1))))
    (q : ∀ j, 1≤j → j≤m-3 → (P (3*a+j) ↔ 4<j)) : Loss a c off P := by
  have :=s.l
  refine w.scan s ?_
  intro b r u v
  have z:r=15 ∨ r=16:=by simp [rim] at v;omega
  have hr : face a k m r P=edgeState (ink P (4*a)) := by
    have t:ink P (4*a)=ink P (3*a+(k+(m-1))) := Bool.eq_iff_iff.mpr (by rw [onB,onB,h])
    unfold face;rw [onB.mpr n,t]
    rcases z with rfl|rfl <;> cases ink P (3*a+(k+(m-1))) <;> decide +kernel
  rw [hr]
  apply spot _ (by omega)
  · intro j l p;rw [w.here s (by omega) (by omega),
      onB.mpr ((q j (by omega) (by omega)).mpr l)];rfl
  intro j l p;rw [w.here s (by omega) (by omega),
    offB.mpr (fun y=>by have := (q j l (by omega)).mp y;omega)];rfl

theorem Levee.two (s : Bounds a c k m) (w : Levee a c k m 1 P)
    (n : P (2*a+(k+m))) (h : ¬P (3*a+(k+(m-1)))) (a0:P (4*a)) (q2:¬P (3*a+2))
    (l:4≤i) (d:i≤m-3) (q : ∀ j, 3≤j → j≤m-3 → (P (3*a+j) ↔ j≠i)) :
    Loss a c off P := by
  have :=s.l
  refine w.scan s ?_
  intro b r u v;have z:r=15 ∨ r=16:=by simp [rim] at v;omega
  have hr : face a k m r P=206 := by
    unfold face;rw [onB.mpr n,offB.mpr h];rcases z with rfl|rfl <;> decide +kernel
  rw [hr,onB.mpr a0]
  refine pier _ l (by omega) ?_ ?_ ?_
  · rw [w.here s (by omega) (by omega),offB.mpr w.q1];rfl
  · rw [w.here s (by omega) (by omega),offB.mpr q2];rfl
  intro j p t;rw [w.here s (by omega) (by omega)]
  simp only [onB,q j p (by omega)];by_cases y:j=i <;> simp [y]

end
end Screen.DuoPass.FanFifth
