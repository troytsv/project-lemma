import ZeroPassBank
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

/-- Joint vacancies through i, including the first possible gap. -/
def weight (a k : Nat) (P : Board) (i : Nat) :=
  pop (CrestPass.hole a P) 1 (i+1) + pop (CrestPass.hole a P) (k+1) (k+i+1)

def shortfall (a : Nat) (P : Board) (i : Nat) := pop (CrestPass.hole a P) 1 (i+1)

theorem growW (a k : Nat) (P : Board) (i : Nat) :
    weight a k P (i+1) = weight a k P i + gap (joint a k P (i+1)) := by
  unfold weight gap
  rw [grow _ (by omega),grow _ (by omega : k+1≤k+(i+1))]
  simp only [joint,Nat.add_assoc,spaceInk]
  omega

theorem growS (a : Nat) (P : Board) (i : Nat) :
    shortfall a P (i+1) = shortfall a P i + space (ink P (3*a+(i+1))) := by
  unfold shortfall
  rw [grow _ (by omega),spaceInk]

structure Head (a j : Nat) (P : Board) : Prop where
  even : j%2=0
  pos : 2≤j
  live : P (3*a+j)
  holes : ∀ t, 1≤t → t<j → ¬P (3*a+t)

theorem stepH (p : Head a j P) {b : Bool} (e : 1≤i) (d : i%2=1)
    (h : i+2<j → b=true) (l : i<j) :
    litPair (joint a k P (i+2)) (joint a k P (i+1)) b=true := by
  have :=p.even
  unfold litPair joint
  by_cases z : i+1=j
  · rw [onB.mpr (show P (3*a+(i+1)) by rw [z];exact p.live)];rfl
  rw [offB.mpr (p.holes _ (by omega) (by omega)),h (by omega)]
  rw [offB.mpr (p.holes (i+2) (by omega) (by omega))];rfl

theorem flow (g : Test) (m : Nat) {b : Bool}
    (p : g.short=false → Head a j P) (q : ¬ P (3*a+1))
    (f : ∀ i, 1≤i → i≤3+2*m → joint a k P i ∈ g.letters)
    (h : (s,weight a k P (3+2*m)%2,b) ∈ g.states)
    (r : g.short=false → 3+2*m<j → b=true) :
    CrestRead.inside (joint a k P) Profile.right m s=1 := by
  induction m generalizing s b with
  | zero =>
    rw [CrestRead.inside]
    refine endHit (e:=b) g ?_ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) (offB.mpr q) ?_
    · have e : weight a k P 0=0 := by
        unfold weight;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
      rw [show 3+2*0=0+1+1+1 by omega,growW,growW,growW,e,Nat.zero_add] at h
      exact h
    cases e:g.short
    · exact stepH (p e) (by omega) (by omega) (r e) (p e).pos
    rfl
  | succ m ih =>
    rw [CrestRead.inside]
    refine ih (b:=litPair (joint a k P (3+2*m+2)) (joint a k P (3+2*m+1)) b)
      (fun i l u=>f i l (by omega)) ?_ (fun e=>stepH (p e) (by omega) (by omega) (r e))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,growW,growW] at h
    exact again g h (f _ (by omega) (by omega)) (f _ (by omega) (by omega))

end
end Screen.DuoPass.FifthHigh.ZeroRead
