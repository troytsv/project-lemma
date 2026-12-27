import ZeroPassOddPivot
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {L : Nat}

/-- If L is odd choose the first center, otherwise choose the high point just above L. -/
theorem lastNorth (r : Nat) (h : Thread a k L (3+2*r+2) P (decide (L%2=0)))
    (p : Head a j P) (j₀ : j≤3+2*r+2) (u : L≤3+2*r+1)
    (q : joint a k P (3+2*r+3)=⟨true,true,false,false⟩) :
    CrestRead.inside (joint a k P) Profile.right r
      (header r (joint a k P) (if L%2=0 then 7 else 16))=1 := by
  rw [header,q]
  by_cases d : L=3+2*r+1
  · subst L
    rw [show decide ((3+2*r+1)%2=0)=true by simp;omega] at h
    rw [ite_eq_left (by omega),h.free (by omega) (by omega),h.last,
      show decide (3+2*r+2=3+2*r+1+1)=true by simp]
    have g:=h.even
    rw [growS,growS,onB.mpr (h.after (3+2*r+2) (by omega) (by omega)),offB.mpr h.lastQ,
      show space false=1 by rfl,show space true=0 by rfl] at g
    refine easy .rimQ r (v:=false) (h.early (by omega)) (fun _=>p) h.q1 (by decide) ?_ ?_
    · rw [show shortfall a P (3+2*r)%2=1 by omega];decide +kernel
    intro _ t
    have :=p.even
    have : j≠3+2*r+1 :=by intro e;exact h.lastQ (e ▸ p.live)
    omega
  have b:=h.same (t:=3+2*r) (by omega)
  rw [h.blank (by omega) (by omega)]
  by_cases l : L%2=0
  · rw [ite_eq_left l,h.blank (by omega) (by omega),show openAt ⟨true,true,false,false⟩
      (node true true) (node true true) 7=148 by decide +kernel]
    rw [decide_eq_true l] at b
    exact even r b l (fun _=>p)
  rw [ite_eq_right l,h.free (by omega) (by omega),decide_eq_false l]
  rw [decide_eq_false l] at b
  change CrestRead.inside (joint a k P) Profile.right r
    (openAt ⟨true,true,false,false⟩ (node true true) (node true true) 16)=1
  rw [show openAt ⟨true,true,false,false⟩ (node true true) (node true true) 16=147 by decide +kernel]
  exact odd r b (by omega) p

theorem lastStrike (r : Nat) (h : Thread a k L (3+2*r+2) P (decide (L%2=1)))
    (u : L≤3+2*r+1) (q : joint a k P (3+2*r+3)=node true true) :
    CrestRead.inside (joint a k P) Profile.right r
      (header r (joint a k P) (if L%2=0 then 16 else 7))=1 := by
  rw [header,q]
  by_cases d : L=3+2*r+1
  · subst L
    rw [show decide ((3+2*r+1)%2=1)=false by simp;omega] at h
    rw [ite_eq_left (by omega),h.free (by omega) (by omega),h.last,show decide (3+2*r+2=3+2*r+1+1)=true by simp]
    have g:=h.even
    rw [growS,growS,onB.mpr (h.after (3+2*r+2) (by omega) (by omega)),offB.mpr h.lastQ,
      show space false=1 by rfl,show space true=0 by rfl] at g
    refine easy (j:=0) .highQ r (v:=false) (h.early (by omega))
      (by intro;contradiction) h.q1 (by decide) ?_ (by intro;contradiction)
    rw [show shortfall a P (3+2*r)%2=1 by omega];decide +kernel
  have b:=h.same (t:=3+2*r) (by omega)
  rw [h.blank (by omega) (by omega)]
  by_cases l : L%2=0
  · rw [ite_eq_left l,h.blank (by omega) (by omega),show openAt (node true true)
      (node true true) (node true true) 16=216 by decide +kernel]
    rw [show decide (L%2=1)=false by simp;omega] at b
    exact even (j:=0) r b l (by intro;contradiction)
  rw [ite_eq_right l,h.free (by omega) (by omega),show decide (L%2=1)=true by simp;omega]
  rw [show decide (L%2=1)=true by simp;omega] at b
  have e:=lastOdd r b (by omega)
  by_cases d : L=3+2*r
  · rw [ite_eq_left d] at e
    rw [show decide (3+2*r+1=L+1)=true by simp [d],
      show openAt (node true true) (node true true) (node true (!(true&&true))) 7=199 by decide +kernel]
    exact e
  rw [ite_eq_right d] at e
  rw [show decide (3+2*r+1=L+1)=false by simp [Ne.symm d],
    show openAt (node true true) (node true true) (node true (!(true&&false))) 7=200 by decide +kernel]
  exact e

end
end Screen.DuoPass.FifthHigh.ZeroRead
