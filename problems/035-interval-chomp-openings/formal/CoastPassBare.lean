import CoastPassOrbit
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem readOrbit {z b : Bool} (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (e : (joint a k P 1).q=true ∨ z=b)
    (h : (s,(space b+space z+(CrestPass.remains a k P (3+2*m)+space (joint a k P 1).q))%2) ∈ orbit b) :
    inside (joint a k P) ⟨true,true,z⟩ m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    apply closeOrbit _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega)) e
    have e : CrestPass.remains a k P 1 + space (joint a k P 1).q = gap (joint a k P 1) := by
      unfold CrestPass.remains
      rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),
        pop0 (by intro j u v;omega)]
      simp only [gap,joint,Nat.add_assoc,spaceInk,Nat.zero_add]
      omega
    rw [show 3+2*0=1+1+1 by omega,follows _ _ _ (by omega),follows _ _ _ (by omega)] at h
    rw [←e]
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
  | succ m ih =>
    rw [inside]
    apply ih (fun j l u=>f _ l (by omega))
    apply nextOrbit _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,follows _ _ _ (by omega),
      follows _ _ _ (by omega)] at h
    rw [show 3+2*m+2=3+2*m+1+1 by omega]
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h


theorem bare (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (cap : ∀ y, P y → y≤4*a)
    (same : P (3*a+1) ∨ (P (4*a) ↔ P (3*a+k+n)))
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (few : pop (CrestPass.hole a P) (n+1) (k+1) ≤ 2) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.l; have :=sz.w
  refine readBoard sz.toSize sz.e (by omega) f q0 cap few ?_
  intro m s e b g
  have tipEq : (joint a k P 1).q=true ∨ ink P (4*a)=(joint a k P n).h := by
    rcases same with q|same
    · exact .inl (onB.mpr q)
    right
    cases eq : ink P (4*a)
    · exact (offB.mpr (mt same.mpr (offB.mp eq))).symm
    · exact (onB.mpr (same.mp (onB.mp eq))).symm
  have eq : pop (CrestPass.hole a P) 1 (a+1) =
      space (joint a k P 1).q + pop (CrestPass.hole a P) 2 (k+n) +
      space (joint a k P n).h + space (ink P (4*a)) := by
    rw [grow _ (by omega)]
    have g₀ : a=k+n+1 := by omega
    rw [g₀]
    rw [grow _ (by omega),Rim.popAdd _ (j:=2) (by omega) (by omega),grow _ (by omega),
      pop0 (by intro j u v;omega),Nat.zero_add]
    simp only [joint,Nat.add_assoc,spaceInk]
    rw [show 4*(k+(n+1))=3*(k+(n+1))+(k+(n+1)) by omega,spaceInk]
  rw [eq,←e] at d
  rw [splitCount _ _ _ _ (by omega)] at d
  rw [←e] at b tipEq
  rw [header]
  apply readOrbit m (fun j l u=>g j l (by omega)) tipEq
  have e' := openOrbit b (g _ (by omega : 1≤3+2*m+3) (by omega))
    (g _ (by omega : 1≤3+2*m+2) (by omega)) (g _ (by omega : 1≤3+2*m+1) (by omega))
  generalize (joint a k P (3+2*m+3))=u at e' d ⊢
  generalize (joint a k P (3+2*m+2))=v at e' d ⊢
  generalize (joint a k P (3+2*m+1))=w at e' d ⊢
  rw [show (space u.h + space (ink P (4*a)) +
    (CrestPass.remains a k P (3+2*m) + space (joint a k P 1).q))%2 =
    (pop (CrestPass.hole a P) (3+2*m+3+1) (k+1)+space u.q+gap v+gap w)%2 by omega]
  exact e'

#print axioms bare
end
end Screen.Coast.Narrow
