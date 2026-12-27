import GapPassLoop
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

theorem land (s : Bounds a c k n) (f : Room a c (3*a) P) (d : Exit)
    (q0 : P (3*a)) (q1 : ink P (3*a+1)=d.head) (q2 : ¬P (3*a+2)) (qn : ¬P (3*a+n))
    (lo : pop (row a P) 3 n % 2=d.parity)
    (full : d.full=true → ∀ j, 3≤j → j<n → P (3*a+j))
    (hi : pop (hole a P) (n+1) (k+n+1) = d.holes)
    (z : ink P (4*a)=d.last) (bound : ∀ y, P y → y≤4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  rw [Rim.popAdd _ (j:=k+1) (by omega) (by omega)] at hi
  have few : pop (hole a P) (n+1) (k+1)≤2 := by
    have : d.holes≤1 := by cases d <;> decide
    omega
  refine readBoard s.toSize s.e (by omega) f q0 bound few ?_
  intro m t b u g
  let i := 3+2*m
  have ft (j) (v : 3≤j) (w : j<n) : d.fits (joint a k P j) :=
    fun e=>onB.mpr (full e _ v w)
  rw [z,header]
  refine loop d _ (fun j v w=>g j v (by omega)) (fun j v w=>ft j v (by omega)) q1 (offB.mpr q2) ?_
  have w:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d.startOK _ u) _ (g (i+3) (by omega) (by omega))) _
    (g (i+2) (by omega) (by omega))) _ (g (i+1) (by omega) (by omega))
  have r₀ : pop (hole a P) (n+1) (k+1)+space (joint a k P (i+3)).h+
      space (joint a k P (i+2)).h+space (joint a k P (i+1)).h+rest a k P i=d.holes := by
    change pop _ _ _+rest a k P n=d.holes at hi
    rw [show rest a k P n=rest a k P (i+3) by rw [show n=i+3 by omega],nextR,nextR,nextR,show i+2+1=i+3 from rfl,
      show i+1+1=i+2 from rfl] at hi
    omega
  have t₀ : (d.parity+(joint a k P (i+2)).q.toNat+(joint a k P (i+1)).q.toNat)%2 =
      tally a P i%2 := by
    rw [show n=i+2+1 by omega] at lo
    change tally a P (i+2)%2=d.parity at lo
    rw [nextT (k:=k) (by omega),nextT (k:=k) (by omega),show i+1+1=i+2 from rfl] at lo
    omega
  have last : (joint a k P (i+3)).q=false := by rw [show i+3=n by omega];exact offB.mpr qn
  rw [ite_eq_left (by exact ⟨by omega,last,ft _ (by omega) (by omega),ft _ (by omega) (by omega)⟩),
    decide_eq_true_eq,←r₀,Nat.add_sub_cancel_left,t₀] at w
  exact w
#print axioms land
end
end Screen.Coast.GapPass
