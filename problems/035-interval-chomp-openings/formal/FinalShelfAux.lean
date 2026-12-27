import FinalShelfOpen
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


def black (z : Bool) : Joint := ⟨false,true,z,true⟩
def blackList : List (Nat × Nat) :=
  [(1016,0),(1413,0),(490,0),(127,1),(500,1),(128,0),(491,1),(487,1),(499,0),(1007,0)]
def bitList := [true,false]

theorem blackStep : (blackList.all fun d => bitList.all fun p => bitList.all fun q =>
    decide ((stride (black p) (black q) d.1,(d.2+space p+space q)%2) ∈ blackList))=true := by
  decide +kernel

theorem blackFin : (blackList.all fun d => bitList.all fun p =>
    if space p=d.2 then
      doneAt (black p) (⟨false,false,false,true⟩ : Joint) (black false) Profile.noQ d.1 == 1
    else true)=true := by decide +kernel

def redList : List (Nat × Nat × Bool) :=
  [(108,0,true),(108,0,false),(66,1,false),(341,0,true),(341,0,false),(106,1,true),
   (340,1,true),(318,1,false)]

theorem redStep : (redList.all fun d => bitList.all fun p => bitList.all fun q =>
    decide ((stride (crown p) (crown q) d.1,(d.2.1+space p+space q)%2,
      (!q && (p || d.2.2))) ∈ redList))=true := by decide +kernel

theorem redFin : (redList.all fun d => bitList.all fun p =>
    if space p=d.2.1 ∧ (p=true ∨ d.2.2=true) then
      doneAt (crown p) (crown false) (crown false) Profile.right d.1 == 1
    else true)=true := by decide +kernel

theorem asBit (b : Bool) : b ∈ bitList := by cases b <;> decide

def Hbit (a k : Nat) (P : Board) (i : Nat) := ink P (3*a+k+i)
def Qbit (a : Nat) (P : Board) (i : Nat) := ink P (3*a+i)

theorem blackRun (n : Nat) {s : Nat} (h : (s,hi a k P (3+2*n)%2) ∈ blackList)
    (g : ∀ i, 3≤i → i≤3+2*n → joint a k P i=black (Hbit a k P i))
    (one : joint a k P 1=black false) (two : joint a k P 2=(⟨false,false,false,true⟩ : Joint)) :
    CrestRead.inside (joint a k P) Profile.noQ n s=1 := by
  induction n generalizing s with
  | zero =>
    change (s,hi a k P 3%2) ∈ blackList at h
    have t := List.all_eq_true.mp (List.all_eq_true.mp blackFin _ h) _ (asBit (Hbit a k P 3))
    have b : space (Hbit a k P 3)=hi a k P 3%2 := by
      have n : hi a k P 0=0 := pop0 (by intro z l u;omega)
      rw [show 3=0+1+1+1 by rfl,hiGrow,hiGrow,hiGrow,n,show 0+1=1 by rfl,
        show 1+1=2 by rfl,show 2+1=3 by rfl,one,two]
      change space (Hbit a k P 3)=(0+1+1+space (Hbit a k P 3))%2
      unfold space; cases Hbit a k P 3 <;> decide
    rw [CrestRead.inside,g _ (by omega) (by omega),two,one]
    simpa only [ite_eq_left b,beq_iff_eq] using t
  | succ n ih =>
    have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp blackStep _ h) _ (asBit (Hbit a k P (3+2*n+2))))
      _ (asBit (Hbit a k P (3+2*n+1))))
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega)]
    apply ih _ (fun i l b => g _ l (by omega))
    have eq : (hi a k P (3+2*(n+1))%2+space (Hbit a k P (3+2*n+2))+
        space (Hbit a k P (3+2*n+1)))%2=hi a k P (3+2*n)%2 := by
      rw [show 3+2*(n+1)=3+2*n+1+1 by omega,hiGrow,hiGrow,
        show 3+2*n+1+1=3+2*n+2 by omega,g _ (by omega) (by omega),g _ (by omega) (by omega)]
      simp only [black];omega
    dsimp only at t;rw [eq] at t;exact t

end UpperShelf
end
end Screen.DuoPass.FifthHigh
