import DuoPassYCore
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def state (m i t : Nat) (b : Bool) :=
  if t<i then (if b then 197 else if i=m-2 then 179 else 176)
  else if i%2=0 then (if b then 216 else 177)
  else if i=t then (if b then 199 else 178)
  else (if b then 200 else 179)

def glyph (i j : Nat) :=
  if j=1 ∨ j=i then behindH
  else if i%2=1 ∧ j=i+1 then first
  else solid

theorem step (z : Bool) (r : Nat) (h : 3+2*r+2≤m-3) (v : 2≤i) :
    stride (glyph i (3+2*r+2)) (glyph i (3+2*r+1)) (state m i (3+2*r+2) z) =
    state m i (3+2*r) z := by
  unfold glyph state
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' (split <;> try omega)
  all_goals decide +kernel

theorem ending (z : Bool) (_h : 10≤m) (v : 2≤i) :
    doneAt (glyph i 3) (glyph i 2) (glyph i 1)
      ⟨true,true,!z⟩ (state m i 3 z) = 1 := by
  rw [show glyph i 1=behindH by simp [glyph]]
  unfold glyph state
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' (split <;> try omega)
  all_goals decide +kernel

theorem read (z : Bool) (h : 10≤m) (v : 2≤i) {f : Nat → Joint}
    (r : Nat) (u : 3+2*r≤m-3) (g : ∀ j, 1≤j → j≤3+2*r → f j=glyph i j) :
    CrestRead.inside f ⟨true,true,!z⟩ r (state m i (3+2*r) z)=1 := by
  induction r with
  | zero =>
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      g _ (by omega) (by omega)]
    exact ending z h v
  | succ r ih =>
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      show 3+2*(r+1)=3+2*r+2 by omega,step z r (by omega) v]
    exact ih (by omega) (fun _ l w => g _ l (by omega))

theorem headerStep (z : Bool) (r : Nat) (d : r=15 ∨ r=16) (h : 10≤m) (v : 2≤i) (u : i≤m-2) (e : m%2=0) :
    openAt ⟨true,true,z,true⟩ solid (glyph i (m-2)) (if i%2=0 then r else 7) =
    state m i (m-3) z := by
  unfold glyph state
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' (split <;> try omega)
  all_goals rcases d with rfl|rfl <;> decide +kernel

#print axioms read
#print axioms headerStep

end
end Screen.DuoPass.Y

