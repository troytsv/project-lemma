import ArchGateRail
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
/-- The six types of high rows reduced to an interval and one possible omission. -/
structure Face (a c k n d L p g r : Nat) (P : Pos) : Prop extends Rail a c k n d L P where
  cases : (d=k+1 ∧ r=0 ∧ ((p=1 ∧ (g=n ∨ g=n-1)) ∨ p=2 ∧ g=n-2)) ∨
    (d≤k ∧ p=1 ∧ 1≤r ∧ r<n ∧ (g=n ∨ g=n-1 ∧ (r≤2 ∨ r=n-1)))
  mask : ∀ i, 1≤i → i≤n → (P (3*a+k+i) ↔ p≤i ∧ i≤g ∧ i≠r)

theorem Face.tally (h : Face a c k n d L p g r P) (l : 1≤i) (v : z≤n+1) :
    pop P (3*a+k+i) (3*a+k+z)=
      min z (g+1) - max i p - (if max i p≤r ∧ r<min z (g+1) then 1 else 0) := by
  have e(y)(u:3*a+k+i≤y)(b:y<3*a+k+z) :
      P y ↔ (y≠3*a+k+r ∧ 3*a+k+max i p≤y) ∧ y<3*a+k+min z (g+1) := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤y)
    rw [h.mask _ (by omega) (by omega)];omega
  let Q : Pos:=fun y=>y≠3*a+k+r
  rw [popRestrict (t:=3*a+k+min z (g+1)) (P:=fun y=>Q y ∧ 3*a+k+max i p≤y) (by omega) e,
    popAbove (P:=Q) (t:=3*a+k+max i p) (by omega) (fun _ _ _=>Iff.rfl)]
  split
  · have u:=popDrop (P:=fun _=>True) (Q:=Q)
      (by omega : 3*a+k+max i p≤3*a+k+r) (by omega : 3*a+k+r<3*a+k+min z (g+1))
      trivial (by intro x _ _;rw [true_and])
    rw [popfull (fun _ _ _=>trivial)] at u
    omega
  rw [popfull (by intro x m w;unfold Q;omega)]
  omega

theorem Face.level (s : Size a c k n) (o : n%2=1) (h : Face a c k n d L p g r P) :
    pop P (3*a) (4*a-1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  have t:=h.cases
  rw [show 4*a-1=3*a+k+n by omega,Rim.popAdd P (by omega : 3*a≤3*a+k+1) (by omega),
    h.tally (by omega) (by omega),Nat.add_assoc (3*a) k 1,h.qcount (Nat.le_refl _)]
  split <;>split <;>omega

theorem Face.extrema (s : Size a c k n) (o : n%2=1) (h : Face a c k n d L p g r P)
    (l : 2≤j) (u : j<n) (e : j%2=0) (v : pop P (3*a+k+(j+1)) (4*a)%2=1) :
    Low P (3*a+k+(j+1)) (4*a) true ∧ High P (3*a+k+(j+1)) (4*a) false := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  have t:=h.cases
  rw [show 4*a=3*a+k+(n+1) by omega,h.tally (by omega) (by omega)] at v
  let m:=if g=r then g-1 else g
  have d:j<m ∧ m%2=1 ∧ ∀ i, j<i → i≤n → (P (3*a+k+i) ↔ i≤m) := by
    refine ⟨?_,?_,?_⟩
    · unfold m;split at v <;>split <;>omega
    · unfold m;split at v <;>split <;>omega
    intro i b c;rw [h.mask i (by omega) c]
    unfold m;split at v <;>split <;>omega
  constructor
  · intro y b a₁ _ q
    have f:= (d.2.2 (j+1) (by omega) (by omega)).mpr d.1
    have z:y=3*a+k+(j+1):=Nat.le_antisymm (Nat.le_of_not_gt fun t=>q _ (Nat.le_refl _) t f) b
    simp;omega
  intro y b a₁ t₁ q
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤y)
  have l₁:=(d.2.2 _ (by omega) (by omega)).mp t₁
  have l₂:m≤n:=by unfold m;split <;>omega
  have y:i=m:=Nat.le_antisymm l₁ (Nat.le_of_not_gt fun f=>q (3*a+k+m) (by omega)
    (by omega) ((d.2.2 _ d.1 l₂).mpr (Nat.le_refl _)))
  simp;omega

theorem Face.low (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1)
    (h : Face a c k n d L p g r P) (v : x<3*a) : ¬goodAt a c off P x := by
  intro b
  rcases (Lens.all s o w h.toRoom (Nat.le_refl _) v).mp b with
      ⟨j,rfl,l,u,e,t,z⟩|⟨j,rfl,l,u,t,z⟩|⟨rfl,t,_⟩
  · rw [h.inner s w l u e] at t
    exact z ⟨t,h.extrema s o l u e t⟩
  · have :=h.slots s o w l u t;omega
  have :=h.level s o;omega
#print axioms Face.low
end Gate
end
end Current.Wide.Arch

