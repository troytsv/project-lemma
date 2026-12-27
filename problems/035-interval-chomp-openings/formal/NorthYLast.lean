import NorthYStep
namespace Screen.DuoPass.Y
open Interval Current Current.Wide Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t n r u : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

def lastJ (i v j : Nat) : Joint :=
  if i=2 then if j=1 then ⟨false,true,false,false⟩ else if j=2 then pair else first
  else if j=1 ∨ j=i then if j=v then pair else behindH
  else if j=v then first else solid

def zone (i j s : Nat) := if i=2 then s=145 else
  if i≤j then s=148 else s=143 ∨ s=131 ∨ s=544 ∨ s=460

def mate (i v : Nat) := v%2=1 ∧ i≤v ∧ v≤i+1

theorem advanceLast (l : 2≤i) (o : mate i x) (d : 3≤j) (p : j%2=1)
    (h : zone i (j+2) y) :
    zone i j (stride (lastJ i x (j+2)) (lastJ i x (j+1)) y) := by
  unfold mate at o
  unfold zone at h
  by_cases f : i=2
  · subst i;rw [ite_eq_left rfl] at h;subst y
    simp only [zone,lastJ,ite_true,show j+1≠1 by omega,show j+1≠2 by omega,
      show j+2≠1 by omega,show j+2≠2 by omega,ite_false]
    decide +kernel
  rw [ite_eq_right f] at h
  simp only [zone,lastJ,f,ite_false]
  by_cases g:i≤j+2
  · rw [ite_eq_left g] at h;subst y
    repeat' first | split | omega | decide +kernel
  rw [ite_eq_right g] at h
  rw [ite_eq_right (by omega : ¬i≤j),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem lastRun {f : Nat → Joint} (l : 2≤i) (o : mate i x)
    (h : ∀ j, 1≤j → j≤3+2*m → f j=lastJ i x j) (s : zone i (3+2*m) y) :
    CrestRead.inside f right m y=1 := by
  induction m generalizing y with
  | succ m ih =>
    rw [CrestRead.inside,h _ (by omega) (by omega),h _ (by omega) (by omega)]
    apply ih (fun _ k u=>h _ k (by omega))
    rw [show 3+2*(m+1)=3+2*m+2 by omega] at s
    exact advanceLast l o (by omega) (by omega) s
  | zero =>
    rw [CrestRead.inside,h 3 (by omega) (by omega),h 2 (by omega) (by omega),h 1 (by omega) (by omega)]
    unfold mate at o;unfold zone at s
    by_cases b:i=2
    · rw [ite_eq_left b] at s
      subst y;subst i
      simp only [lastJ,ite_true] <;> decide +kernel
    rw [ite_eq_right b] at s
    by_cases e:i=3
    · subst i;rw [ite_eq_left (by omega)] at s;subst y
      rw [show x=3 by omega];decide +kernel
    rw [ite_eq_right (by omega)] at s
    have a : lastJ i x 1=behindH:=by simp [lastJ,b,show 1≠x by omega]
    have g : lastJ i x 2=solid:=by simp [lastJ,b,show 2≠i by omega,show 2≠x by omega,solid]
    have t : lastJ i x 3=solid:=by simp [lastJ,b,show 3≠i by omega,show 3≠x by omega,solid]
    rw [a,t,g]
    rcases s with rfl|rfl|rfl|rfl <;> decide +kernel

theorem lastCheck {f : Nat → Joint} (l : 2≤i) (o : mate i x) (u : i<3+2*m+3)
    (h : ∀ j, 1≤j → j<3+2*m+3 → f j=lastJ i x j)
    (p : f (3+2*m+3)=⟨true,true,false,false⟩) :
    CrestRead.inside f right m (header m f 7)=1 := by
  apply lastRun l o (fun _ k v=>h _ k (by omega))
  rw [header,p,h _ (by omega) (by omega),h _ (by omega) (by omega)]
  unfold mate at o
  unfold zone lastJ
  repeat' first | split | omega | decide +kernel
#print axioms lastCheck
end
end Screen.DuoPass.Y
