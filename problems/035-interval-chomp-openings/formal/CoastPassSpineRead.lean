import CoastPassSpineEnd
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def mark (t i : Nat) := if t≤i then 1 else 0

theorem spine (m : Nat) (l : 1≤t)
    (f : ∀ i, 1≤i → i≤3+2*m → joint a k P i ∈ signs)
    (h : ∀ i, i<3+2*m → mark t (i+1)=mark t i+space (joint a k P (i+1)).u)
    (q : P (3*a+1))
    (g : (s,height a P (3+2*m)%2,mark t (3+2*m)) ∈ marks) :
    inside (joint a k P) Profile.right m s=1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    apply postN _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) (onB.mpr q)
    have e : height a P 0=0 := pop0 (by intro y l u;omega)
    have g₀ : mark t 0=0 := ite_eq_right (by omega)
    rw [show 3+2*0=0+1+1+1 by omega,rise,rise,rise,e,h _ (by omega),
        h _ (by omega),h _ (by omega),g₀,Nat.zero_add,Nat.zero_add] at g
    simpa only [Nat.zero_add,joint] using g
  | succ m ih =>
    rw [inside]
    apply ih (fun i l u=>f i l (by omega)) (fun i u=>h i (by omega))
    apply nextN _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,rise,rise,h _ (by omega),h _ (by omega)] at g
    exact g

theorem spineIn (m : Nat) (eq : 3+2*m+3=n) (l : 1≤t) (u : t≤n)
    (f : ∀ i, 1≤i → i≤n → joint a k P i ∈ signs)
    (h : ∀ i, 1≤i → i≤n → (P (2*a+k+i) ↔ i≠t))
    (q : P (3*a+1))
    (g : (s,((if t=n then 1 else 0)+height a P n)%2) ∈ leadN) :
    inside (joint a k P) Profile.right m (header m (joint a k P) s)=1 := by
  have b (z) (l : 1≤z) (u : z≤n) :
      space (joint a k P z).u=(if t=z then 1 else 0) := by
    by_cases d : t=z
    · simp only [joint,offB.mpr (mt (h _ l u).mp (by omega)),ite_eq_left d];rfl
    simp only [joint,onB.mpr ((h _ l u).mpr (by omega)),ite_eq_right d];rfl
  have d (i) (w : i<n) : mark t (i+1)=mark t i+space (joint a k P (i+1)).u := by
    rw [b _ (by omega) (by omega)]
    unfold mark; repeat' split
    all_goals omega
  have y : mark t n=1 := ite_eq_left u
  rw [←b n (by omega) (by omega),←eq,rise,rise,rise] at g
  rw [←eq,d _ (by omega),d _ (by omega),d _ (by omega)] at y
  apply spine m l (fun i j k=>f i j (by omega)) (fun i l=>d i (by omega)) q
  apply preN _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega)) (f _ (by omega) (by omega)) y
  simpa only [joint,Nat.add_assoc] using g

#print axioms spineIn
end
end Screen.Coast.Narrow
