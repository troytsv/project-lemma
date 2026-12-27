import FanFifthEndLaw

namespace Screen.Coast.LowJ
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo


theorem north (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠k+(m-2) ∧ z≠k+m)) :
    Answer a c P (2*a+(k+m)) (2*a+m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine river s f ((q 0 (by omega)).mpr (by omega)) (by omega) (by omega) (by omega) (by omega) ?_
  intro n R hn w
  have body (z) (l:3≤z) (u:z≤m-1) : joint a k R z=first := by
    rw [w.here _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr (by omega)),
      decide_eq_true (by omega : z<m),decide_eq_true (by omega : z≠m),
      decide_eq_false (by omega : ¬(m<z ∧ z<m))]
    simp [first]
  have foot (z) (l:1≤z) (u:z≤2) : joint a k R z=Profile.pair := by
    rw [w.here _ l (by omega),offB.mpr (by rw [q _ (by omega)];omega),
      decide_eq_true (by omega : z≠m),decide_eq_false (by omega : ¬(m<z ∧ z<m))]
    simp [Profile.pair]
  have head : header n (joint a k R) 6=108 := by
    rw [header,body (3+2*n+2) (by omega) (by omega),body (3+2*n+1) (by omega) (by omega),
      hn,w.here m (by omega) (by omega)]
    simp;decide +kernel
  rw [head]
  suffices ∀ t,t≤n → CrestRead.inside (joint a k R) right t 108=1 from
    this _ (Nat.le_refl _)
  intro t
  induction t with
  | zero =>
    intro _
    rw [CrestRead.inside,body 3 (by omega) (by omega),foot 2 (by omega) (by omega),foot 1 (by omega) (by omega)]
    decide +kernel
  | succ t ih =>
    intro u
    rw [CrestRead.inside,body _ (by omega) (by omega),body _ (by omega) (by omega)]
    rw [show stride first first 108=108 by decide +kernel]
    exact ih (by omega)
#print axioms north

end
end Screen.Coast.LowJ
