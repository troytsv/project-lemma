import CoastPassMatch
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem readAll {z : Bool} (m : Nat)
    (f : ∀ j, 1≤j → j≤3+2*m → joint a k P j ∈ glyphs)
    (h : (s,CrestPass.remains a k P (3+2*m)+space (joint a k P 1).q) ∈ runSet z) :
    inside (joint a k P) ⟨true,true,z⟩ m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    apply hit _ (f 3 (by omega) (by omega)) (f 2 (by omega) (by omega))
      (f 1 (by omega) (by omega))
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
    apply go _ (f _ (by omega) (by omega)) (f _ (by omega) (by omega))
    rw [show 3+2*(m+1)=3+2*m+1+1 by omega,follows _ _ _ (by omega),
      follows _ _ _ (by omega)] at h
    rw [show 3+2*m+2=3+2*m+1+1 by omega]
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem matched (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (cap : ∀ y, P y → y≤4*a)
    (same : P (4*a) ↔ P (3*a+k+n))
    (d : pop (hole a P) 1 (k+n) ∈ ([2,4] : List Nat))
    (few : pop (hole a P) (n+1) (k+1) ≤ 2) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.l; have :=sz.w
  refine readBoard sz.toSize sz.e (by omega) f q0 cap few ?_
  intro m s e b g
  have tipEq : ink P (4*a)=(joint a k P n).h := by
    cases eq : ink P (4*a)
    · exact (offB.mpr (mt same.mpr (offB.mp eq))).symm
    · exact (onB.mpr (same.mp (onB.mp eq))).symm
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),grow _ (by omega),
      pop0 (by intro j u v; omega),Nat.zero_add,←spaceInk] at d
  rw [tipEq,←e,header]
  rw [←e] at b d
  rw [splitCount _ _ _ _ (by omega)] at d
  apply readAll m (fun j l u=>g j l (by omega))
  apply land b (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    (g _ (by omega) (by omega))
  rw [Nat.add_comm] at d
  simpa only [Nat.add_assoc,joint] using d

#print axioms matched
end
end Screen.Coast.Narrow
