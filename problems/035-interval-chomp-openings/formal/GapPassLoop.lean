import GapPassBase
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

def row (a : Nat) (P : Board) (j : Nat) := P (3*a+j)
def tally (a : Nat) (P : Board) (j : Nat) := pop (row a P) 3 (j+1)
def rest (a k : Nat) (P : Board) (j : Nat) := pop (hole a P) (k+1) (k+j+1)

theorem nextT (u : 2≤j) :
    tally a P (j+1) = tally a P j + (joint a k P (j+1)).q.toNat := by
  unfold tally
  rw [grow _ (by omega)]
  simp only [joint,inkNat]
  rfl

theorem nextR :
    rest a k P (j+1) = rest a k P j + space (joint a k P (j+1)).h := by
  unfold rest
  rw [grow _ (by omega)]
  simp only [joint,Nat.add_assoc,spaceInk]

theorem loop (d : Exit) (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (l : ∀ j, 3≤j → j≤3+2*m → d.fits (joint a k P j))
    (q : (joint a k P 1).q=d.head) (b : (joint a k P 2).q=false)
    (h : (t,tally a P (3+2*m)%2,rest a k P (3+2*m)) ∈ d.states) :
    inside (joint a k P) ⟨true,true,d.last⟩ m t=1 := by
  induction m generalizing t with
  | zero =>
    have w:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (d.endOK) _ h) _ (f 3 (by omega) (by omega))) _
        (f 2 (by omega) (by omega))) _ (f 1 (by omega) (by omega))
    have z : tally a P 2=0 := pop0 (by intro i p q;omega)
    have e : rest a k P 0=0 := pop0 (by intro i p q;omega)
    have a₀ : tally a P 3%2=(joint a k P 3).q.toNat := by
      rw [nextT (k:=k) (j:=2) (by omega),z,Nat.zero_add]
      cases (joint a k P 3).q <;> decide
    have b₀ : rest a k P 3=space (joint a k P 3).h + space (joint a k P 2).h +
        space (joint a k P 1).h := by
      rw [nextR (j:=2),nextR (j:=1),nextR (j:=0),e];simp only [Nat.reduceAdd];omega
    rw [inside]
    rw [ite_eq_left (by exact ⟨a₀,b₀,l 3 (by omega) (by omega),b,q⟩),beq_iff_eq] at w
    exact w
  | succ m ih =>
    rw [inside]
    apply ih (fun j p u=>f j p (by omega)) (fun j p u=>l j p (by omega))
    have w:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (d.stepOK) _ h) _ (f (3+2*m+2) (by omega) (by omega))) _ (f (3+2*m+1) (by omega) (by omega))
    let i:=3+2*m
    have r₀ : rest a k P (3+2*(m+1)) = rest a k P i +
        (space (joint a k P (i+2)).h + space (joint a k P (i+1)).h) := by
      rw [show 3+2*(m+1)=i+2 by omega,nextR,nextR,show i+1+1=i+2 from rfl]
      omega
    have t₀ : (tally a P (3+2*(m+1))%2 + (joint a k P (i+2)).q.toNat +
        (joint a k P (i+1)).q.toNat)%2=tally a P i%2 := by
      rw [show 3+2*(m+1)=i+2 by omega,nextT (k:=k) (by omega),nextT (k:=k) (by omega),show i+1+1=i+2 from rfl]
      omega
    rw [r₀,ite_eq_left (by exact ⟨Nat.le_add_left _ _,l (i+2) (by omega) (by omega),
      l (i+1) (by omega) (by omega)⟩),decide_eq_true_eq,Nat.add_sub_cancel,t₀] at w
    exact w
#print axioms loop
end
end Screen.Coast.GapPass
