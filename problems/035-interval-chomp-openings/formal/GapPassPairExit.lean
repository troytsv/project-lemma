import GapPassLand
import GapPassPairLow
import CrestPassShape
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

structure Frame (a c n : Nat) (P : Board) (v : Bool) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  q2 : ¬P (3*a+2)
  qn : ¬P (3*a+n)
  hi : ∀ j, n<j → j<a → P (3*a+j)
  full : v=true → ∀ j, 3≤j → j<n → P (3*a+j)
  even : pop (row a P) 3 n % 2=v.toNat
  top : ∀ j, P (4*a+j) ↔ j≤1 ∨ j=a ∨ j=a+1 ∧ v=true

variable {v : Bool} (s : Bounds a c k n) (b : Frame a c n P v)
include s b
theorem Frame.lower (x : Nat) (l : x≤3*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have h (i) (t : 1≤i) (u : i≤n) : P (3*a+k+i) := by
    rw [Nat.add_assoc]
    exact b.hi _ (by omega) (by omega)
  exact guard s b.f b.q0 b.q1 ((b.top 0).mpr (by omega)) h (capTwo s b.f b.q0 b.q1 b.q2 h) x l

theorem landPair (d : Exit)
    (lx : 3*a<x) (ly : 3*a<y) (nx : x<3*a+3 ∨ 3*a+n≤x) (ny : y<3*a+3 ∨ 3*a+n≤y)
    (u : d.full=true → v=true) (p : d.parity=v.toNat)
    (one : d.head=true ↔ 3*a+1≠x ∧ 3*a+1≠y)
    (zero : d.last=true ↔ 4*a≠x ∧ 4*a≠y)
    (z : (d.holes=0 ∧ (x≤3*a+n ∨ 4*a≤x) ∧ (y≤3*a+n ∨ 4*a≤y)) ∨
      (d.holes=1 ∧ 3*a+n<x ∧ x<4*a ∧ (y≤3*a+n ∨ 4*a≤y)))
    (top : ∀ i, 0<i → (i≤1 ∨ i=a ∨ i=a+1 ∧ v=true) →
       D a c x (4*a+i) ∨ D a c y (4*a+i)) :
    Loss a c off (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R := duo a c P x y
  have u₀ (i) (l : i≤a) : R (3*a+i) ↔ P (3*a+i) ∧ 3*a+i≠x ∧ 3*a+i≠y := by
    unfold R duo cut D
    constructor
    · rintro ⟨⟨p,h₁⟩,h₂⟩;exact ⟨p,by omega⟩
    rintro ⟨p,h₁,h₂⟩;exact ⟨⟨p,by omega⟩,by omega⟩
  have g (i) (l : 3≤i) (u : i<n) : row a R i ↔ row a P i := by
    unfold row
    rw [u₀ i (by omega)]
    exact and_iff_left (by omega)
  refine land s (P:=R) (kept s.toSize b.f (by omega) (by omega)) d
    ((u₀ 0 (by omega)).mpr ⟨b.q0,by omega⟩) ?_ (fun t=>b.q2 t.1.1)
    (fun t=>b.qn t.1.1) ?_ ?_ ?_ ?_ ?_
  · apply Bool.eq_iff_iff.mpr
    rw [onB,u₀ _ (by omega),one,eq_true b.q1,true_and]
  · rw [popEq g,p,b.even]
  · intro t i l r
    exact (g i l r).mpr (b.full (u t) i l r)
  · have holes (i) (l : n+1≤i) (r : i<k+n+1) :
        hole a R i ↔ 3*a+i=x ∨ 3*a+i=y := by
      unfold CrestPass.hole
      rw [u₀ i (by omega),eq_true (b.hi _ (by omega) (by omega)),true_and]
      omega
    rcases z with ⟨t,v,w⟩|⟨t,l,r,w⟩
    · rw [t]
      exact pop0 (by intro i l r;rw [holes i l r];omega)
    rw [t]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    refine popSingle (x:=i) (by omega) (by omega) ((holes _ (by omega) (by omega)).mpr (.inl rfl)) ?_
    intro j l r h; have := (holes _ l r).mp h;omega
  · apply Bool.eq_iff_iff.mpr
    rw [onB,show 4*a=3*a+a by omega,u₀ _ (by omega),show 3*a+a=4*a by omega,
      eq_true (show P (4*a) from (b.top 0).mpr (by omega)),true_and,zero]
  intro y' p
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt e)
  exact (top i (by omega) ((b.top i).mp p.1.1)).elim p.1.2 p.2

#print axioms Frame.lower
#print axioms landPair
end
end Screen.Coast.GapPass
