import ZeroPassStrip
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem wipe (sz : Bounds a c k m) (f : Ready a c P)
    (q : ¬P (3*a+1)) (q0 : P (3*a)) (cap : ∀ z, P z → z<4*a)
    (D : ∀ j, j<a → (P (2*a+j) ↔ j≠m-2 ∧ j≠k+m))
    (Z : ∀ j, m-2≤j → j<a → (P (3*a+j) ↔ j=k+(m-1)))
    (b : shortfall a P (m-3)%2=1) : Loss a c off P := by
  have :=sz.w;have :=sz.l;have :=sz.offset;have :=sz.sum
  refine check sz .clear f (by rw [show 2*a=2*a+0 by omega,D _ (by omega)];omega) q0 cap ?_ ?_
  · intro j l u
    rw [D j (by omega),Z j (by omega) (by omega)]
    simp [Lane.atV];omega
  intro r d
  have headerZ : header r (joint a k P) Lane.clear.start = 132 := by
    let J := joint a k P
    have e : J (3+2*r+3)=⟨false,true,false,false⟩ ∧
        J (3+2*r+2)=⟨false,true,true,true⟩ ∧ J (3+2*r+1)=⟨false,false,false,true⟩ := by
      simp only [J,joint,Joint.mk.injEq,offB,onB,
        Nat.add_assoc (3*a) k, Nat.add_assoc (2*a) k]
      repeat' first | constructor | rw [D _ (by omega)] | rw [Z _ (by omega) (by omega)] | omega
    change header r J _=132
    rw [header,e.1,e.2.1,e.2.2]
    decide +kernel
  rw [headerZ]
  refine flow (j:=0) .wiped r (b:=false) (by intro;contradiction) q ?_ ?_ (by intro; contradiction)
  · intro i h t
    have e : ¬P (3*a+k+i) := by rw [Nat.add_assoc,Z _ (by omega) (by omega)];omega
    have d₁ : P (2*a+i) := (D _ (by omega)).mpr (by omega)
    have d₂ : P (2*a+k+i) := by rw [Nat.add_assoc,D _ (by omega)];omega
    unfold joint
    rw [onB.mpr d₁,onB.mpr d₂,offB.mpr e]
    cases ink P (3*a+i) <;> decide
  have e : pop (CrestPass.hole a P) (k+1) (k+(3+2*r)+1)=3+2*r := by
    rw [popfull]; exact Nat.sub_eq_of_eq_add' (by omega)
    intro i l u
    rw [CrestPass.hole,Z _ (by omega) (by omega)];omega
  unfold weight
  rw [e,show 3+2*r=m-3 by omega,←shortfall,show (shortfall a P (m-3)+(m-3))%2=0 by omega]
  decide

end
end Screen.DuoPass.FifthHigh.ZeroRead
