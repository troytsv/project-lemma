import ZeroPassCore
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {L : Nat} {extra : Bool}

theorem lowLeft (r : Nat) (h : Thread a k (3+2*r+1) (3+2*r+2) P extra)
    (z : extra=true → Head a j P) :
    CrestRead.inside (joint a k P) Profile.right (r+1) (if extra then 148 else 216)=1 := by
  let t:=3+2*r
  have p:=h.after (t+2) (by unfold t;omega) (by omega)
  have o : joint a k P (3+2*r+2)=node true (!extra) := by
    rw [h.free (by omega) (by omega)];simp
  have e:=h.even
  unfold t at p
  rw [growS,growS,onB.mpr p,offB.mpr h.lastQ,show space true=0 by rfl,show space false=1 by rfl] at e
  have v : shortfall a P (3+2*r)%2=1 := by omega
  rw [CrestRead.inside,o,h.last]
  cases extra
  · refine easy (j:=0) .highQ r (v:=false) (h.early (by omega)) (by intro; contradiction) h.q1
      (by decide) ?_ (by intro;contradiction)
    rw [v];decide +kernel
  refine easy .coreQ r (v:=false) (h.early (by omega)) (fun _=> z rfl) h.q1 (by decide) ?_ ?_
  · rw [v];decide +kernel
  intro _ l
  have j₁:=z rfl; have :=j₁.even
  have : j≠3+2*r+1 := by intro d;exact h.lastQ (d ▸ j₁.live)
  exact False.elim (j₁.holes _ (by omega) (by omega) p)

theorem even (r : Nat) (h : Thread a k L (3+2*r) P extra) (l : L%2=0)
    (z : extra=true → Head a j P) :
    CrestRead.inside (joint a k P) Profile.right r (if extra then 148 else 216)=1 := by
  have :=h.low;have :=h.top
  induction r with
  | zero =>
    have d : L=2:= by omega
    subst L
    have p:=h.after 3 (by omega) (by omega)
    cases extra
    · have w :=h.early (i:=1) (by omega) 1 (by omega) (by omega)
      rw [CrestRead.inside,h.free (by omega) (by omega),h.last,w,offB.mpr h.q1]
      decide +kernel
    have g:=z rfl
    have :=g.even;have :=g.pos
    have : j≠2:=by intro o;exact h.lastQ (o ▸ g.live)
    exact False.elim (g.holes _ (by omega) (by omega) p)
  | succ r ih =>
    by_cases d : L=3+2*r+1
    · subst L;exact lowLeft r h z
    rw [CrestRead.inside,h.blank (by omega) (by omega),h.blank (by omega) (by omega),
      show stride (node true true) (node true true) (if extra then 148 else 216)=
        (if extra then 148 else 216) by cases extra <;> decide +kernel]
    exact ih (h.same (t:=3+2*r) (by omega)) (by omega)

end
end Screen.DuoPass.FifthHigh.ZeroRead
