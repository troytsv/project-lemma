import FinalShelfMachine
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


def lo (a : Nat) (P : Board) (i : Nat) := pop (CrestPass.hole a P) 1 (i+1)
def hi (a k : Nat) (P : Board) (i : Nat) := pop (CrestPass.hole a P) (k+1) (k+i+1)

theorem loGrow (a k i : Nat) (P : Board) :
    lo a P (i+1)=lo a P i+space (joint a k P (i+1)).q := by
  unfold lo;rw [grow _ (by omega)];simp only [joint,spaceInk]

theorem hiGrow (a k i : Nat) (P : Board) :
    hi a k P (i+1)=hi a k P i+space (joint a k P (i+1)).h := by
  unfold hi;rw [grow _ (by omega)];simp only [joint,spaceInk,Nat.add_assoc]

structure Bright (a j : Nat) (P : Board) : Prop where
  low : 2≤j
  even : j%2=0
  mem : P (3*a+j)
  first : ∀ t, 1≤t → t<j → ¬P (3*a+t)

theorem dualRun (n : Nat) {L : List PairState} (r : transitions L=true)
    (f : terminal L=true) (w : Bright a j P) (d : PairState)
    (h : d ∈ L) (g : ∀ i, 1≤i → i≤3+2*n → joint a k P i ∈ glyphs)
    (b : lo a P (3+2*n)%2=d.q) (p : hi a k P (3+2*n)%2=d.h)
    (v : 3+2*n<j → d.flag=true) :
    CrestRead.inside (joint a k P) Profile.right n d.s=1 ∨
    CrestRead.inside (joint a k P) Profile.right n d.t=1 := by
  have := w.low; have := w.even
  induction n generalizing d with
  | zero =>
    have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp f _ h) _ (g 3 (by omega) (by omega))) _ (g 2 (by omega) (by omega)))
      _ (g 1 (by omega) (by omega))
    have m1 : (joint a k P 1).q=false := offB.mpr (w.first _ (by omega) (by omega))
    have m2 : (joint a k P 2).q=true ∨ (joint a k P 3).q=false ∧ d.flag=true := by
      by_cases m : j=2
      · subst j;exact .inl (onB.mpr w.mem)
      exact .inr ⟨offB.mpr (w.first _ (by omega) (by omega)),v (by omega)⟩
    rw [show 3+2*0=0+1+1+1 by rfl,loGrow a k,loGrow a k,loGrow a k,
      show lo a P 0=0 from pop0 (by intro z b r;omega)] at b
    rw [show 3+2*0=0+1+1+1 by rfl,hiGrow,hiGrow,hiGrow,
      show hi a k P 0=0 from pop0 (by intro z b r;omega)] at p
    simp only [Nat.zero_add,show 1+1=2 by rfl,show 2+1=3 by rfl] at b p
    unfold PairState.fin at t
    rw [ite_eq_left (And.intro m1 ⟨m2,by omega,by omega⟩)] at t
    simpa only [CrestRead.inside,Bool.or_eq_true,beq_iff_eq] using t
  | succ n ih =>
    let u := joint a k P (3+2*n+2)
    let z := joint a k P (3+2*n+1)
    have m := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp r _ h)
      _ (g (3+2*n+2) (by omega) (by omega))) _ (g (3+2*n+1) (by omega) (by omega))
    rw [CrestRead.inside,CrestRead.inside]
    apply ih (d.next u z) (of_decide_eq_true m) (fun i l b => g i l (by omega))
    · rw [show 3+2*(n+1)=3+2*n+1+1 by omega,loGrow a k,loGrow a k,
        show 3+2*n+1+1=3+2*n+2 by omega] at b
      simp only [PairState.next,u,z];omega
    · rw [show 3+2*(n+1)=3+2*n+1+1 by omega,hiGrow,hiGrow,
        show 3+2*n+1+1=3+2*n+2 by omega] at p
      simp only [PairState.next,u,z];omega
    intro b
    by_cases j' : j=3+2*n+1
    · have m : z.q=true := onB.mpr (j' ▸ w.mem)
      simp only [PairState.next,m,Bool.true_or]
    have m : u.q=false := offB.mpr (w.first _ (by omega) (by omega))
    simp only [PairState.next,m,v (by omega),Bool.not_false,Bool.and_self,Bool.or_true]

#print axioms dualRun

end UpperShelf
end
end Screen.DuoPass.FifthHigh
