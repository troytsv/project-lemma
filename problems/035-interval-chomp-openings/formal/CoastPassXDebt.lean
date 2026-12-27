import CoastPassXMatch
import DuoPassJDefs
import DuoPassYPairsCount
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

structure Archway (a n j t : Nat) (P : Board) : Prop where
  l : 3≤j
  u : j<n
  o : j%2=1
  e : t%2=0
  tl : 2≤t
  tu : t<j
  low : ∀ z, z≤t → P (3*a+z)
  paired : ∀ z, 3≤z → z<j → z%2=1 → (P (3*a+z) ↔ P (3*a+z+1))
  upper : ∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠n+1)
  top : ∀ z, P (4*a+z) ↔ 1≤z ∧ z≤t ∧ z≠2

theorem Archway.debt (sz : Bounds a c k n) (v : Archway a n j t P) :
    pop (CrestPass.hole a P) 1 (a+1)%2=1 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=v.l;have :=v.u;have :=v.o;have :=v.tl
  have f := Screen.DuoPass.Y.pairedCount (CrestPass.hole a P) 3 ((j-3)/2) (by
    intro i u
    unfold CrestPass.hole
    rw [←Nat.add_assoc (3*a) (3+2*i)]
    exact not_congr (v.paired _ (by omega) (by omega) (by omega)))
  rw [show 3+2*((j-3)/2)=j by omega] at f
  have z : pop (CrestPass.hole a P) j a = 2 := by
    have h (x) (l : j≤x) (u : x<a) : CrestPass.hole a P x ↔ x=j ∨ x=n+1 := by
      unfold CrestPass.hole;rw [v.upper _ l u];omega
    have q :=popDrop (P:=CrestPass.hole a P) (Q:=fun x=>x=n+1)
      (Nat.le_refl j) (by omega : j<a) ((h j (by omega) (by omega)).mpr (.inl rfl))
      (by intro i l u;rw [h _ l u];omega)
    have d:=popDrop (P:=fun x=>x=n+1) (Q:=fun _=>False)
      (by omega : j≤n+1) (by omega : n+1<a) rfl (by intro i l u;simp)
    rw [pop0 (by intro _ _ _;simp)] at d
    omega
  have q : CrestPass.hole a P a := by
    unfold CrestPass.hole
    rw [show 3*a+a=4*a+0 by omega,v.top];omega
  rw [grow _ (by omega),bit1 q,Rim.popAdd _ (by decide : 1≤3) (by omega),
    pop0 (by intro i l u h;exact h (v.low i (by omega))),Rim.popAdd _ (by omega : 3≤j) (by omega),z]
  omega

theorem Archway.cardX (_sz : Bounds a c k n) (v : Archway a n j t P) :
    pop P (4*a+1) (4*a+n+1)+1=t := by
  have :=v.tl;have :=v.tu;have :=v.u
  have h:=popDrop (P:=fun z=>z≤4*a+t) (Q:=P) (x:=4*a+2)
    (by omega : 4*a+1≤4*a+2) (by omega : 4*a+2<4*a+n+1) (by omega)
    (by
      intro z l u
      obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
      rw [v.top];omega)
  rw [Rim.popAdd (fun z=>z≤4*a+t) (by omega : 4*a+1≤4*a+t+1) (by omega), popfull (P:=fun z=>z≤4*a+t) (by intro z l u;omega),
    pop0 (P:=fun z=>z≤4*a+t) (by intro z l u;omega)] at h
  exact h.trans (by omega)

#print axioms Archway.debt
#print axioms Archway.cardX
end
end Screen.Coast.Narrow
