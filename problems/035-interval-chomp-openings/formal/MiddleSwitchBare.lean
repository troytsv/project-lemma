import MiddleSwitchBareBelow
namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem shearBare (s : Bounds a c k n) (small : 4≤j) (large : j≤n-3) (l : 2≤i) (u : i<j)
    (f : Room a c (3*a) P) (cap : ∀ z,P z→z≤4*a)
    (row : ∀ t,t≤a→(P (3*a+t) ↔ t≠1 ∧ t≠i ∧ t≠j ∧ t≠k+n ∧ t≠x ∧ t≠y))
    (shape : (j<x ∧ x≤k+n-2 ∧ x≠n ∧ y=n ∧ (x<n → x%2=0 ∨ x=n-1)) ∨
      (x=n ∧ y=n-1) ∨ (j<x ∧ x<n-1 ∧ x%2=1 ∧ y=k+x+1)) : Loss a c off P := by
  have :=s.sum; have :=s.offset;have :=s.l;have :=s.w
  have q0 : P (3*a) := (row 0 (by omega)).mpr (by omega)
  have tipEq : P (4*a) := by
    rw [show 4*a=3*a+a by omega]
    exact (row a (by omega)).mpr (by omega)
  have count : pop (CrestPass.hole a P) (n+1) (k+1) = if n<x ∧ x≤k then 1 else 0 := by
    split
    · apply popSingle (x:=x) (by omega) (by omega)
      · unfold CrestPass.hole
        rw [row x (by omega)]
        omega
      intro z d h
      unfold CrestPass.hole
      rw [row z (by omega)]
      omega
    apply pop0
    intro z d h nh
    exact nh ((row z (by omega)).mpr (by omega))
  refine readBoard s.toSize s.e (by omega) f q0 cap (by rw [count];split <;>omega) ?_
  intro m r mn z g
  rw [onB.mpr tipEq]
  rw [count] at z
  have w : Shear.Rows (joint a k P) k n i j x y := by
    refine ⟨l,u,g,?_,?_⟩
    · intro v d h
      simp only [joint,onB]
      rw [row v (by omega)]
      omega
    intro v d h
    simp only [joint,onB,Nat.add_assoc]
    rw [row (k+v) (by omega)]
    omega
  rcases shape with ⟨jx,xx,ne,yn,e⟩|xy|⟨jx,xn,e,yn⟩
  · by_cases nx : n<x
    · simp only [and_iff_right nx] at z
      exact Shear.aboveN w large (by omega) mn nx xx yn z
    rw [ite_eq_right (by omega)] at z
    rcases e (by omega) with ev|last
    · exact Shear.evenLow w (by omega) mn jx (by omega) yn ev z
    exact Shear.nearN w large (by omega) mn (.inl ⟨last,yn⟩) z
  · rw [ite_eq_right (by omega)] at z
    exact Shear.nearN w large (by omega) mn (.inr xy) z
  · rw [ite_eq_right (by omega)] at z
    exact Shear.oddLow w small (by omega) mn jx xn yn e z

#print axioms shearBare
end
end Screen.Coast

