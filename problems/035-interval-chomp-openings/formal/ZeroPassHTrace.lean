import ZeroPassHCells
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

def flag (i n : Nat) := if i≤3+2*n then 2 else 1-i%2

theorem whereAt (j : Nat) (h : i≤3+2*j+2)
    (u : ¬P (3*a+(k+i))) (r : ∀ t,i<t → t≤3+2*j+2 → P (3*a+(k+t))) :
    readPair (joint a k P (3+2*j+2)) (joint a k P (3+2*j+1))=flag i j := by
  have f (t) (b : i<t) (v : t≤3+2*j+2) : (joint a k P t).h=true := by
    simp only [joint,onB,Nat.add_assoc (3*a) k];exact r _ b v
  have d : (joint a k P i).h=false := by simp only [joint,offB,Nat.add_assoc (3*a) k];exact u
  by_cases e : i=3+2*j+2
  · rw [e] at d
    unfold readPair flag
    rw [d];simp;split <;> omega
  unfold readPair flag
  rw [f _ (by omega) (by omega),ite_eq_left rfl]
  by_cases v : i=3+2*j+1
  · rw [v] at d
    rw [d];simp;split <;> omega
  rw [f _ (by omega) (by omega),ite_eq_left rfl,ite_eq_left (by omega)]

theorem stepFlag (n : Nat)
    (u : ¬P (3*a+(k+i))) (r : ∀ t,i<t → t≤3+2*n+2 → P (3*a+(k+t))) :
    move (flag i (n+1)) (joint a k P (3+2*n+2)) (joint a k P (3+2*n+1))=flag i n := by
  by_cases d : i≤3+2*n+2
  · rw [show flag i (n+1)=2 by unfold flag;split <;>omega]
    exact whereAt n d u r
  unfold move flag
  repeat' first | rfl | omega | split

theorem traceH (n : Nat)
    (g : ∀ t,1≤t → t≤3+2*n → joint a k P t ∈ glyphs)
    (l : 4≤i) (u : ¬P (3*a+(k+i)))
    (r : ∀ t,i<t → t≤3+2*n → P (3*a+(k+t)))
    (f : ∀ t,1≤t → t≤3+2*n → (P (3*a+t) ↔ t≠1 ∧ t≠3))
    (h : (s,weight a k P (3+2*n)%2) ∈ tab (flag i n)) :
    CrestRead.inside (joint a k P) Profile.right n s=1-i%2 := by
  induction n generalizing s with
  | zero =>
    have z : weight a k P 0=0 := by
      unfold weight;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
    rw [show flag i 0=1-i%2 by unfold flag;split <;>omega,
      show 3+2*0=0+1+1+1 by omega,growW,growW,growW,z,Nat.zero_add] at h
    rw [CrestRead.inside]
    exact finish (by omega) h (g _ (by omega) (by omega)) (by simp only [joint,offB];rw [f _ (by omega) (by omega)];omega)
      (g _ (by omega) (by omega)) (by simp only [joint,onB];rw [f _ (by omega) (by omega)];omega)
      (g _ (by omega) (by omega)) (by simp only [joint,offB];rw [f _ (by omega) (by omega)];omega)
  | succ n ih =>
    rw [CrestRead.inside]
    apply ih (fun _ b v=>g _ b (by omega)) (fun _ b v=>r _ b (by omega)) (fun _ b v=>f _ b (by omega))
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,growW,growW] at h
    rw [←stepFlag n u (fun _ b v=>r _ b (by omega))]
    exact walk (by unfold flag;split <;>omega) h
      (g _ (by omega) (by omega)) (by simp only [joint,onB];rw [f _ (by omega) (by omega)];omega)
      (g _ (by omega) (by omega)) (by simp only [joint,onB];rw [f _ (by omega) (by omega)];omega)

#print axioms traceH

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
