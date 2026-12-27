import CoastPassMore
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem bareAny (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (cap : ∀ y, P y → y≤4*a)
    (same : P (3*a+1) ∨ (P (4*a) ↔ P (3*a+k+n)))
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (v : ∃ j, n<j ∧ j≤k ∧ P (3*a+j)) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.l; have :=sz.w
  have :=sz.e;have :=sz.odd
  obtain ⟨r,r₀⟩ : ∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,e⟩ : ∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  have g : ∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs := by
    intro j l u
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> cases ink P (3*a+k+j) <;> decide
  have z : enters (outside n (Profile.slot a P) r 3) (pop (CrestPass.hole a P) (n+1) (k+1)) := by
    rw [←r₀,←Nat.zero_add (pop _ _ _)]
    refine throughCenter r (by decide) (by intro; rwa [r₀]) ?_
    intro j l u
    unfold Profile.slot
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> decide
  obtain ⟨b₀,b,b₁⟩:=z
  refine (lowerBoard sz.toSize (CrestWord.certify r₀ e) f.toReady cap).mp ?_
  rw [calculate,tip,onB.mpr (f.haveAt (2*a) (by omega) (by omega)),onB.mpr q0]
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
  rw [←e] at b₁ tipEq
  rw [header]
  apply readOrbit m (fun j l u=>g j l (by omega)) tipEq
  have e' := openOrbit b (g _ (by omega : 1≤3+2*m+3) (by omega))
    (g _ (by omega : 1≤3+2*m+2) (by omega)) (g _ (by omega : 1≤3+2*m+1) (by omega))
  generalize (joint a k P (3+2*m+3))=u at e' d ⊢
  generalize (joint a k P (3+2*m+2))=v at e' d ⊢
  generalize (joint a k P (3+2*m+1))=w at e' d ⊢
  rw [show (space u.h + space (ink P (4*a)) +
    (CrestPass.remains a k P (3+2*m) + space (joint a k P 1).q))%2 =
    (b₀+space u.q+gap v+gap w)%2 by omega]
  exact e'

#print axioms bareAny
end
end Screen.Coast.Narrow
