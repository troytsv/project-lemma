import ZeroPassEvenPivot
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {L : Nat}

theorem right (r : Nat) (h : Thread a k (3+2*r+2) (3+2*r+2) P false)
    (z : Head a j P) :
    CrestRead.inside (joint a k P) Profile.right (r+1) 147=1 := by
  have e:=h.even
  rw [growS,growS,offB.mpr h.lastQ,show space false=1 by rfl] at e
  rw [CrestRead.inside,h.last,h.early (i:=3+2*r+1) (by omega) _ (by omega) (by omega)]
  cases q:ink P (3*a+(3+2*r+1))
  · rw [q,show space false=1 by rfl] at e
    refine easy .coreQ r (v:=true) (h.early (by omega)) (fun _=>z) h.q1 (by decide) ?_ (by intros;rfl)
    rw [show shortfall a P (3+2*r)%2=0 by omega]
    decide +kernel
  rw [q,show space true=0 by rfl] at e
  refine easy .coreQ r (v:=true) (h.early (by omega)) (fun _=>z) h.q1 (by decide) ?_ (by intros;rfl)
  rw [show shortfall a P (3+2*r)%2=1 by omega]
  decide +kernel

theorem odd (r : Nat) (h : Thread a k L (3+2*r) P false) (l : L%2=1)
    (z : Head a j P) :
    CrestRead.inside (joint a k P) Profile.right r 147=1 := by
  have :=h.low;have :=h.top
  induction r with
  | zero =>
    have d : L=3:=by omega
    subst L
    have t:=h.even
    have q:=h.early (i:=3) (by omega)
    rw [show 3+2*0=0+1+1+1 by omega,growS,growS,growS,offB.mpr h.q1,offB.mpr h.lastQ,
      show space false=1 by rfl,show shortfall a P 0=0 by exact pop0 (by intros;omega)] at t
    rw [CrestRead.inside,h.last,q _ (by omega) (by omega),q _ (by omega) (by omega),offB.mpr h.q1]
    cases u:ink P (3*a+2)
    · rw [u] at t;contradiction
    decide +kernel
  | succ r ih =>
    by_cases d : L=3+2*r+2
    · subst L;exact right r h z
    rw [CrestRead.inside,h.blank (by omega) (by omega),
      h.free (by omega) (by omega),show stride (node true true) (node true (!((false:Bool) &&
      decide (3+2*r+1=L+1)))) 147=147 by simp;decide +kernel]
    exact ih (h.same (t:=3+2*r) (by omega)) (by omega)

theorem lastOdd (r : Nat) (h : Thread a k L (3+2*r) P true) (l : L%2=1) :
    CrestRead.inside (joint a k P) Profile.right r (if L=3+2*r then 199 else 200)=1 := by
  have :=h.low;have :=h.top
  induction r with
  | zero =>
    rw [ite_eq_left (by omega)]
    refine easy (j:=0) .highQ 0 (v:=false) (h.early (by omega)) (by intro;contradiction) h.q1
      (by decide) ?_ (by intro; contradiction)
    rw [h.even];decide +kernel
  | succ r ih =>
    by_cases d : L=3+2*(r+1)
    · rw [ite_eq_left d]
      refine easy (j:=0) .highQ _ (v:=false) (h.early (by omega)) (by intro;contradiction) h.q1
        (by decide) ?_ (by intro; contradiction)
      rw [h.even];decide +kernel
    rw [ite_eq_right d,CrestRead.inside,h.blank (by omega) (by omega),h.free (by omega) (by omega)]
    have t :=ih (h.same (t:=3+2*r) (by omega)) (by omega)
    have b : stride (node true true) (node true (!((true:Bool) && decide (3+2*r+1=L+1)))) 200 =
        if L=3+2*r then 199 else 200 := by
      by_cases d : L=3+2*r
      · rw [ite_eq_left d,show decide (3+2*r+1=L+1)=true by simp [d]];decide +kernel
      rw [ite_eq_right d,show decide (3+2*r+1=L+1)=false by simp [Ne.symm d]];decide +kernel
    rw [b];exact t

end
end Screen.DuoPass.FifthHigh.ZeroRead
