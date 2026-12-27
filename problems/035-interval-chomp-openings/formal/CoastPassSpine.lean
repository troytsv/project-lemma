import CoastPassDouble
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


def west : List (Nat × Nat) := [(16,1),(8,0),(17,0),(9,1)]
def leadN : List (Nat × Nat) := [(12,1),(5,0),(11,1),(13,0)]

theorem westStep {u v : Slot} (g : (s,(x+v.q.toNat+u.q.toNat)%2) ∈ west)
    (a₁ : u.d=true) (a₂ : v.d=true) : (shrink u v s,x%2) ∈ west := by
  have d : (west.all fun p => slots.all fun u => slots.all fun v =>
    decide ((shrink u v p.1,(p.2+u.q.toNat+v.q.toNat)%2) ∈ west)) = true := by decide +kernel
  have a : u ∈ slots := by rcases u with ⟨q,d⟩; cases q <;> rw [show d=true from a₁] <;> decide
  have b : v ∈ slots := by rcases v with ⟨q,d⟩; cases q <;> rw [show d=true from a₂] <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ g) _ a) _ b
  rw [show ((x+v.q.toNat+u.q.toNat)%2+u.q.toNat+v.q.toNat)%2=x%2 by omega] at h
  exact of_decide_eq_true h

theorem westEnd {u : Slot} (g : (s,(x+u.q.toNat)%2) ∈ west)
    (a₁ : u.d=true) : (beginAt u s,x%2) ∈ leadN := by
  have d : (west.all fun p => slots.all fun u =>
    decide ((beginAt u p.1,(p.2+u.q.toNat)%2) ∈ leadN)) = true := by decide +kernel
  have a : u ∈ slots := by rcases u with ⟨q,d⟩; cases q <;> rw [show d=true from a₁] <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp d _ g) _ a
  rw [show ((x+u.q.toNat)%2+u.q.toNat)%2=x%2 by omega] at h
  exact of_decide_eq_true h

def height (a : Nat) (P : Board) (i : Nat) := pop P (3*a+1) (3*a+i+1)

theorem rise (a : Nat) (P : Board) (i : Nat) :
    height a P (i+1) = height a P i + (ink P (3*a+(i+1))).toNat := by
  unfold height
  rw [grow _ (by omega),←Nat.add_assoc (3*a) i]
  by_cases t : P (3*a+i+1)
  · rw [bit1 t,onB.mpr t];rfl
  rw [bit0 t,offB.mpr t];rfl

theorem westRun (r : Nat)
    (d : (s,(z+height a P (n+(1+2*r)))%2) ∈ west)
    (f : ∀ j, n<j → j≤n+(1+2*r) → P (2*a+j)) :
    (outside n (Profile.slot a P) r s,(z+height a P n)%2) ∈ leadN := by
  induction r generalizing s with
  | zero =>
    rw [outside];apply westEnd
    · rw [show n+(1+2*0)=n+1 by omega,rise,←Nat.add_assoc] at d
      exact d
    exact onB.mpr (f _ (by omega) (by omega))
  | succ r ih =>
    rw [outside]
    apply ih _ (fun j l u=>f j l (by omega))
    apply westStep _ (onB.mpr (f _ (by omega) (by omega))) (onB.mpr (f _ (by omega) (by omega)))
    rw [show n+(1+2*(r+1))=n+(1+2*r)+1+1 by omega,rise,rise,←Nat.add_assoc,←Nat.add_assoc] at d
    simpa only [Profile.slot,←Nat.add_assoc n (1+2*r)] using d

theorem westOpen (r : Nat) (eq : n+(1+2*r)=k) (w : n+3≤k)
    (b : (Profile.slot a P k=dark ∧ P (2*a+(k-1))) ∨
          (Profile.slot a P k=lit ∧ Profile.slot a P (k-1)=dark))
    (f : ∀ j, n<j → j+1<k → P (2*a+j))
    (e : (z+height a P k)%2=0) :
    (outside n (Profile.slot a P) r 3,(z+height a P n)%2) ∈ leadN := by
  cases r with
  | zero => omega
  | succ r =>
    rw [outside,show n+(1+2*r+2)=k by omega,show n+(1+2*r+1)=k-1 by omega]
    apply westRun r _ (fun i l u=>f i l (by omega))
    rw [show k=n+(1+2*r)+1+1 by omega,rise,rise] at e
    let q := Profile.slot a P k
    let p := Profile.slot a P (k-1)
    have m : (z+height a P (n+(1+2*r)) + p.q.toNat + q.q.toNat)%2=0 := by
      unfold p q Profile.slot
      rw [show k-1=n+(1+2*r)+1 by omega,show k=n+(1+2*r)+1+1 by omega];simpa only [Nat.add_assoc] using e
    have d : (q=dark ∧ p.d=true) ∨ (q=lit ∧ p=dark) :=
      b.imp (fun h=>⟨h.1,onB.mpr h.2⟩) id
    change (shrink q p 3,_) ∈ west
    generalize p=p₀ at m d ⊢
    generalize q=q₀ at m d ⊢
    rcases d with ⟨rfl,h⟩|⟨rfl,rfl⟩
    · rcases p₀ with ⟨w₀,u⟩
      rw [show u=true from h] at m ⊢
      cases w₀ <;> simp only [dark,Bool.toNat_false,Bool.toNat_true] at m
      · rw [show (z+height a P (n+(1+2*r)))%2=0 by omega];decide +kernel
      rw [show (z+height a P (n+(1+2*r)))%2=1 by omega];decide +kernel
    simp only [lit,dark,Bool.toNat_false] at m
    rw [show (z+height a P (n+(1+2*r)))%2=0 by omega];decide +kernel

#print axioms westOpen
end
end Screen.Coast.Narrow
