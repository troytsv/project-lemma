import EdgeFifthNRead
namespace Screen.DuoPass.EdgeFifth
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CoastPass
noncomputable section
open Current.Wide.Arch
variable {a c k n i j r m x y t : Nat} {P : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {f : Nat → Joint} {v w x₁ x₂ : Joint}

/-- At a cut through a pair, the next odd position repeats the last even position. -/
abbrev Valid (t : Nat) (v x₂ x₁ : Joint) :=
  (x₂=pair ∧ x₁=lastN ∧ ((v=first ∧ (t=145 ∨ t=516)) ∨ (v=pair ∧ (t=142 ∨ t=497)))) ∨
  (x₂=lastN ∧ x₁=behindH ∧ ((v=first ∧ (t=173 ∨ t=725 ∨ t=169)) ∨ (v=pair ∧ (t=723 ∨ t=167))))

theorem next (h : Valid t v x₂ x₁) (e : w=first ∨ w=pair) :
    Valid (stride v w t) w x₂ x₁ := by
  rcases h with ⟨rfl,rfl,⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩⟩|
    ⟨rfl,rfl,⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩⟩ <;>
    rcases e with rfl|rfl <;> decide +kernel

theorem done (h : Valid t v x₂ x₁) : doneAt v x₂ x₁ right t=1 := by
  rcases h with ⟨rfl,rfl,⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩⟩|
    ⟨rfl,rfl,⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩⟩ <;> decide +kernel

def Lower (f : Nat → Joint) (b : Nat) :=
  (∀ i, 3≤i → i<b → f i=first ∨ f i=pair) ∧
  (∀ i, 3≤i → i+1<b → i%2=1 → f i=f (i+1))

theorem Lower.trim {u b} (h : Lower f b) (e : u≤b) : Lower f u :=
  ⟨fun i p q=>h.1 i p (by omega),fun i p q=>h.2 i p (by omega)⟩

theorem remaining (m : Nat) (h : Valid t (f (3+2*m)) (f 2) (f 1)) (l : Lower f (3+2*m+1)) :
    inside f right m t=1 := by
  induction m generalizing t with
  | zero =>
    rw [inside];exact done h
  | succ m ih =>
    rw [inside]
    apply ih _ (l.trim (by omega))
    rw [l.2 (3+2*m) (by omega) (by omega) (by omega)]
    exact next h (l.1 _ (by omega) (by omega))

theorem waiting (m : Nat) (l : 4≤j) (u : j≤3+2*m)
    (x : f 1=behindH) (y : f 2=lastN) (d : f j=notch)
    (low : Lower f j) (prev : f (j-1)=first)
    (upper : ∀ z, j<z → z≤3+2*m → f z=first) :
    inside f right m 174=1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [inside]
    by_cases e : j=3+2*m+2
    · rw [←e,d,show 3+2*m+1=j-1 by omega,prev]
      apply remaining m _ (low.trim (by omega))
      rw [x,y,low.2 (3+2*m) (by omega) (by omega) (by omega),show 3+2*m+1=j-1 by omega,prev]
      decide +kernel
    rw [upper _ (by omega) (by omega)]
    by_cases e : j=3+2*m+1
    · rw [←e,d]
      apply remaining m _ (low.trim (by omega))
      rw [x,y,show 3+2*m=j-1 by omega,prev]
      decide +kernel
    rw [upper _ (by omega) (by omega),show stride first first 174=174 by decide +kernel]
    exact ih (by omega) fun z a b=>upper z a (by omega)

theorem readPaired (m : Nat) (l : 4≤j) 
    (base : (j=3+2*m+3 ∧ f 1=lastN ∧ f 2=pair) ∨ (j<3+2*m+3 ∧ f 1=behindH ∧ f 2=lastN))
    (d : f j=notch) (low : Lower f j) (prev : f (j-1)=first)
    (upper : ∀ z, j<z → z≤3+2*m+3 → f z=first) :
    inside f right m (header m f 7)=1 := by
  rw [header]
  rcases base with ⟨e,x,y⟩|⟨e,x,y⟩
  · rw [←e,d,show 3+2*m+2=j-1 by omega,prev]
    apply remaining m _ (low.trim (by omega))
    rw [x,y,low.2 (3+2*m) (by omega) (by omega) (by omega)]
    rcases low.1 (3+2*m+1) (by omega) (by omega) with h|h <;> rw [h] <;> decide +kernel
  rw [upper _ (by omega) (by omega)]
  by_cases a : j=3+2*m+2
  · rw [←a,d,show 3+2*m+1=j-1 by omega,prev]
    apply remaining m _ (low.trim (by omega))
    rw [x,y,low.2 (3+2*m) (by omega) (by omega) (by omega),show 3+2*m+1=j-1 by omega,prev]
    decide +kernel
  rw [upper _ (by omega) (by omega)]
  by_cases a : j=3+2*m+1
  · rw [←a,d]
    apply remaining m _ (low.trim (by omega))
    rw [x,y,show 3+2*m=j-1 by omega,prev]
    decide +kernel
  rw [upper _ (by omega) (by omega),show openAt first first first 7=174 by decide +kernel]
  exact waiting m l (by omega) x y d low prev fun z a b=>upper z a (by omega)
#print axioms readPaired
end
end Screen.DuoPass.EdgeFifth
