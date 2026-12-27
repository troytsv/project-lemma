import ZeroPassFlow
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

inductive Lane | full | dent | clear deriving DecidableEq
def Lane.atV (l : Lane) (m j : Nat) : Prop :=
  match l with
  | .full => True
  | .dent => j≠m+1
  | .clear => False

def Lane.start : Lane → Nat
  | .full => 7
  | .dent => 16
  | .clear => 6

def Lane.cap (l : Lane) : Nat := if l=.clear then 3 else 12

theorem stable (l : Lane) (r : Nat) (h : ∀ j, m<j → j≤m+(1+2*r) →
      (P (3*a+j) ↔ l.atV m j) ∧ P (2*a+j)) :
    CrestRead.outside m (Profile.slot a P) r l.cap=l.start := by
  induction r with
  | zero =>
    obtain ⟨q,d⟩:=h (m+1) (by omega) (by omega)
    rw [CrestRead.outside,Profile.slot,onB.mpr d]
    cases l
    · rw [onB.mpr (q.mpr trivial)];decide +kernel
    · rw [offB.mpr (mt q.mp (fun p=>p rfl))];decide +kernel
    · rw [offB.mpr (mt q.mp id)];decide +kernel
  | succ r ih =>
    have r1 (j) (a₀ : m+1<j) (u : j≤m+(1+2*(r+1))) :
        Profile.slot a P j=if l=.clear then ⟨false,true⟩ else ⟨true,true⟩ := by
      obtain ⟨q,d⟩:=h _ (by omega : m<j) u
      rw [Profile.slot,onB.mpr d]
      cases l
      · rw [onB.mpr (q.mpr trivial)];rfl
      · rw [onB.mpr (q.mpr (Ne.symm (by omega : m+1≠j)))];rfl
      rw [offB.mpr (mt q.mp id)];rfl
    rw [CrestRead.outside,r1 _ (by omega) (by omega),r1 _ (by omega) (by omega),
      show shrink (if l=.clear then ⟨false,true⟩ else ⟨true,true⟩)
        (if l=.clear then ⟨false,true⟩ else ⟨true,true⟩) l.cap=l.cap by cases l <;> decide +kernel]
    exact ih (fun j e u=>h j e (by omega))

theorem check (sz : Bounds a c k m) (l : Lane) (f : Ready a c P)
    (p0 : P (2*a)) (q0 : P (3*a)) (stop : ∀ i, P i → i<4*a)
    (v : ∀ j, m<j → j≤k → (P (3*a+j) ↔ l.atV m j) ∧ P (2*a+j))
    (g : ∀ r, 3+2*r+3=m →
      CrestRead.inside (joint a k P) Profile.right r (header r (joint a k P) l.start)=1) :
    Loss a c off P := by
  have :=sz.e;have :=sz.odd;have :=sz.l;have :=sz.w
  obtain ⟨r,h⟩:∃ r, m+(1+2*r)=k:=⟨(k-m)/2,by omega⟩
  obtain ⟨d,b⟩:∃ d, 3+2*d+3=m:=⟨(m-6)/2,by omega⟩
  have o : CrestRead.outside m (Profile.slot a P) r 3=l.start := by
    cases r with
    | zero => omega
    | succ r =>
      have t (j) (u : m+1<j) (e : j≤k) :
          Profile.slot a P j=if l=.clear then ⟨false,true⟩ else ⟨true,true⟩ := by
        obtain ⟨q,d⟩:=v _ (by omega : m<j) e
        rw [Profile.slot,onB.mpr d]
        cases l
        · rw [onB.mpr (q.mpr trivial)];rfl
        · rw [onB.mpr (q.mpr (Ne.symm (by omega : m+1≠j)))];rfl
        rw [offB.mpr (mt q.mp id)];rfl
      rw [CrestRead.outside,t _ (by omega) (by omega),t _ (by omega) (by omega),
        show shrink (if l=.clear then ⟨false,true⟩ else ⟨true,true⟩)
          (if l=.clear then ⟨false,true⟩ else ⟨true,true⟩) 3=l.cap by cases l <;> decide +kernel]
      exact stable l r (fun j a u=>v j a (by omega))
  refine (lowerBoard sz.toSize (CrestWord.certify h b) f (fun _ x=>Nat.le_of_lt (stop _ x))).mp ?_
  rw [calculate,Profile.tip,onB.mpr p0,onB.mpr q0,
    offB.mpr (show ¬P (4*a) by intro p;have :=stop _ p;omega)]
  change CrestRead.inside (joint a k P) Profile.right d (header d (joint a k P) (CrestRead.outside m (Profile.slot a P) r 3))=1
  rw [o]
  exact g d b

end
end Screen.DuoPass.FifthHigh.ZeroRead
