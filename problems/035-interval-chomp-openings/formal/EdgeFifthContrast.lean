import EdgeFifthLineN
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {g h : Nat → Joint} {t : Nat}
abbrev Relief (s : Nat) := s=169 ∨ s=167 ∨ s=173 ∨ s=725 ∨ s=723

def Twin (g h : Nat → Joint) (m : Nat) :=
  g 1=lastN ∧ g 2=first ∧ h 1=behindH ∧ h 2=notch ∧
  ∀ i, 3≤i → i≤m → g i=h i ∧ (g i=first ∨ g i=pair)

def either (g h : Nat → Joint) (n s : Nat) :=
  CrestRead.inside g right n s=1 ∨ CrestRead.inside h right n s=1

theorem relief (n : Nat) (r : Relief t) (p : Twin g h (3+2*n)) : either g h n t := by
  induction n generalizing t with
  | zero =>
    obtain ⟨g₁,g₂,h₁,h₂,top⟩:=p
    obtain ⟨a,b⟩:=top 3 (by omega) (by omega)
    unfold either
    rw [CrestRead.inside,CrestRead.inside,g₁,g₂,h₁,h₂,←a]
    rcases b with b|b <;> rw [b] <;> rcases r with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  | succ n ih =>
    obtain ⟨g₁,g₂,h₁,h₂,top⟩:=p
    obtain ⟨a,b⟩:=top (3+2*n+2) (by omega) (by omega)
    obtain ⟨c,d⟩:=top (3+2*n+1) (by omega) (by omega)
    unfold either
    rw [CrestRead.inside,CrestRead.inside,←a,←c]
    apply ih _ ⟨g₁,g₂,h₁,h₂,fun i l u=>top i l (by omega)⟩
    rcases b with b|b <;> rcases d with d|d <;> rw [b,d] <;>
      rcases r with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem waitTwin (n : Nat) (l : 3≤j) (u : j≤3+2*n)
    (x : g j=notch) (y : h j=notch) (p : Twin g h (j-1))
    (z : ∀ t, j<t → t≤3+2*n → g t=first ∧ h t=first) : either g h n 174 := by
  induction n with
  | zero =>
    obtain rfl : j=3 := by omega
    unfold either
    rw [CrestRead.inside,CrestRead.inside,x,y,p.1,p.2.1,p.2.2.1,p.2.2.2.1];decide +kernel
  | succ n ih =>
    unfold either
    rw [CrestRead.inside,CrestRead.inside]
    by_cases a : j=3+2*n+2
    · have t:=p.2.2.2.2 (3+2*n+1) (by omega) (by omega)
      rw [←a,x,y,←t.1]
      apply relief _ _ ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,fun i l u=>p.2.2.2.2 i l (by omega)⟩
      rcases t.2 with t|t <;> rw [t] <;> decide +kernel
    have t :=z (3+2*n+2) (by omega) (by omega)
    rw [t.1,t.2]
    by_cases a : j=3+2*n+1
    · rw [←a,x,y]
      exact relief _ (by decide +kernel)
        ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,fun i l u=>p.2.2.2.2 i l (by omega)⟩
    have v :=z (3+2*n+1) (by omega) (by omega)
    rw [v.1,v.2,show stride first first 174=174 by decide +kernel]
    exact ih (by omega) fun i l u=>z i l (by omega)

theorem twin (n : Nat) (l : 3≤j) (u : j<3+2*n+3)
    (x : g j=notch) (y : h j=notch) (p : Twin g h (j-1))
    (z : ∀ t, j<t → t≤3+2*n+3 → g t=first ∧ h t=first) :
    CrestRead.inside g right n (header n g 7)=1 ∨ CrestRead.inside h right n (header n h 7)=1 := by
  have t:=z (3+2*n+3) u (by omega)
  rw [header,header,t.1,t.2]
  by_cases a : j=3+2*n+2
  · have t:=p.2.2.2.2 (3+2*n+1) (by omega) (by omega)
    rw [←a,x,y,←t.1]
    apply relief _ _ ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,fun i l u=>p.2.2.2.2 i l (by omega)⟩
    rcases t.2 with t|t <;> rw [t] <;> decide +kernel
  have v:=z (3+2*n+2) (by omega) (by omega)
  rw [v.1,v.2]
  by_cases a : j=3+2*n+1
  · rw [←a,x,y]
    exact relief _ (by decide +kernel)
      ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,fun i l u=>p.2.2.2.2 i l (by omega)⟩
  have w:=z (3+2*n+1) (by omega) (by omega)
  rw [w.1,w.2,show openAt first first first 7=174 by decide +kernel]
  exact waitTwin n l (by omega) x y p fun i l u=>z i l (by omega)
#print axioms twin
end
end Screen.DuoPass.EdgeFifth.Solo
