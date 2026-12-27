import FinalShelfAux
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


structure Red (a j : Nat) (P : Board) : Prop where
  low : 3≤j
  odd : j%2=1
  mem : P (3*a+j)
  first : ∀ t, 1≤t → t<j → ¬P (3*a+t)

theorem redRun (n : Nat) {s : Nat} {flag : Bool}
    (h : (s,lo a P (3+2*n)%2,flag) ∈ redList)
    (g : ∀ i, 1≤i → i≤3+2*n → joint a k P i=crown (Qbit a P i))
    (w : Red a j P) (b : 3+2*n<j → flag=true) :
    CrestRead.inside (joint a k P) Profile.right n s=1 := by
  have := w.low;have := w.odd
  induction n generalizing s flag with
  | zero =>
    change (s,lo a P 3%2,flag) ∈ redList at h
    have t := List.all_eq_true.mp (List.all_eq_true.mp redFin _ h) _ (asBit (Qbit a P 3))
    have q1 : Qbit a P 1=false := offB.mpr (w.first _ (by omega) (by omega))
    have q2 : Qbit a P 2=false := offB.mpr (w.first _ (by omega) (by omega))
    have r : Qbit a P 3=true ∨ flag=true := by
      by_cases v : j=3
      · subst j;exact .inl (onB.mpr w.mem)
      exact .inr (b (by omega))
    have e : space (Qbit a P 3)=lo a P 3%2 := by
      have n : lo a P 0=0 := pop0 (by intro z l u;omega)
      rw [show 3=0+1+1+1 by rfl,loGrow a k,loGrow a k,loGrow a k,n,show 0+1=1 by rfl,
        show 1+1=2 by rfl,show 2+1=3 by rfl,g 1 (by omega) (by omega),g 2 (by omega) (by omega),
        q1,q2]
      change space (Qbit a P 3)=(0+1+1+space (Qbit a P 3))%2
      unfold space;cases Qbit a P 3 <;> decide
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      g _ (by omega) (by omega),q2,q1]
    simpa only [ite_eq_left (And.intro e r),beq_iff_eq] using t
  | succ n ih =>
    have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp redStep _ h) _ (asBit (Qbit a P (3+2*n+2))))
      _ (asBit (Qbit a P (3+2*n+1))))
    have eq : (lo a P (3+2*(n+1))%2+space (Qbit a P (3+2*n+2))+
        space (Qbit a P (3+2*n+1)))%2=lo a P (3+2*n)%2 := by
      rw [show 3+2*(n+1)=3+2*n+1+1 by omega,loGrow a k,loGrow a k,
        show 3+2*n+1+1=3+2*n+2 by omega,g _ (by omega) (by omega),g _ (by omega) (by omega)]
      simp only [crown];omega
    dsimp only at t;rw [eq] at t
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    apply ih t (fun i l r => g i l (by omega))
    intro e
    have q : Qbit a P (3+2*n+1)=false := offB.mpr (w.first _ (by omega) (by omega))
    rw [q,Bool.not_false,Bool.true_and]
    by_cases d : j=3+2*n+2
    · have z : Qbit a P (3+2*n+2)=true := onB.mpr (d ▸ w.mem)
      rw [z,Bool.true_or]
    rw [b (by omega),Bool.or_true]

theorem redStart (p q r : Bool) : (openAt (lost p) (crown q) (crown r) 13,
    (1+space p+space q+space r)%2,(!r && q)) ∈ redList := by
  cases p <;> cases q <;> cases r <;> decide +kernel

theorem redTrace (n : Nat) (w : Red a j P) (l : j≤3+2*n+3)
    (u : joint a k P (3+2*n+3)=lost (Qbit a P (3+2*n+3)))
    (g : ∀ i, 1≤i → i≤3+2*n+2 → joint a k P i=crown (Qbit a P i))
    (e : lo a P (3+2*n+3)%2=1) :
    CrestRead.inside (joint a k P) Profile.right n (header n (joint a k P) 13)=1 := by
  have := w.odd
  let p := Qbit a P (3+2*n+3)
  let q := Qbit a P (3+2*n+2)
  let r := Qbit a P (3+2*n+1)
  have d := redStart p q r
  rw [show 3+2*n+3=3+2*n+1+1+1 by omega,loGrow a k,loGrow a k,loGrow a k,
      show 3+2*n+1+1+1=3+2*n+3 by omega,show 3+2*n+1+1=3+2*n+2 by omega] at e
  change (lo a P (3+2*n)+space r+space q+space p)%2=1 at e
  rw [show (1+space p+space q+space r)%2=lo a P (3+2*n)%2 by omega] at d
  rw [header,u,g _ (by omega) (by omega),g _ (by omega) (by omega)]
  apply redRun n d (fun i l r => g i l (by omega)) w
  intro b
  have eq : j=3+2*n+2 := by omega
  have q' : q=true := onB.mpr (eq ▸ w.mem)
  have r' : r=false := offB.mpr (w.first _ (by omega) (by omega))
  rw [q',r'];decide

#print axioms redTrace

end UpperShelf
end
end Screen.DuoPass.FifthHigh
