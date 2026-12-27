import ZeroPassBranchTop
namespace Screen.DuoPass.FifthHigh.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (h : Gaps a c k m j P)
include s h

theorem Gaps.edge (d : Odd a c k m) : ¬goodAt a c off P (4*a-2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  have p:P (4*a-2) := by rw [show 4*a-2=3*a+(k+(m-1)) by omega,h.q _ (by omega)];omega
  have rv:=h.right
  rw [show 5*a-1=5*a-2+1 by omega, grow _ (by omega)] at rv
  by_cases q:P (5*a-2)
  · rw [bit1 q] at rv
    let R:=duo a c P (4*a-2) (3*a+1)
    have eq (i) (u:i≤a) : R (3*a+i) ↔ i≠1 ∧ i≠j ∧ i≠k+m-1 ∧ i≠k+m := by
      unfold R;rw [duo_eq,h.q i u];unfold Gone D;omega
    have cap (z) (b:R z) (v:4*a<z) : 4*a+k+j<z ∧ z<5*a-2 := by
      have :=h.cap z b.1.1 v;have d:=b.1.2;have w:=b.2;unfold D at d w;omega
    have b : P (3*a+1):=(h.q 1 (by omega)).mpr (by omega)
    apply Answer.reject (y:=3*a+1)
    refine ⟨p,⟨b,by unfold D;omega⟩,d (P:=R) (ZeroRead.holdDuo s h.f (by omega) (by omega))
      ((eq 0 (by omega)).mpr (by omega)) (fun q=>((eq 1 (by omega)).mp q).1 rfl)
      ((eq 2 (by omega)).mpr (by omega)) (fun i l u=>(eq i (by omega)).mpr (by omega))
      (by rw [show 4*a=3*a+a by omega,eq _ (by omega)];omega)
      (by intro i l u;rw [eq _ (by omega)];omega) (by intro z b v;have :=cap z b v;omega)
      (Narrow.two (by omega) (by omega) (by omega) (by omega) p b (by omega) (h.holes s) c) ?_⟩
    unfold ys
    rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (l:=4*a+k+1) (by intro z v w p;have :=cap _ p (by omega);omega),Nat.zero_add,
      Rim.popAdd _ (j:=5*a-2) (by omega) (by omega),
      pop0 (l:=5*a-2) (by intro z v w p;have :=cap _ p (by omega);omega),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    omega
  rw [bit0 q,Nat.add_zero] at rv
  let R:=duo a c P (4*a-2) (4*a)
  apply Answer.reject (y:=4*a)
  refine ⟨p,⟨h.a0 s,by unfold D;omega⟩,shearDry (P:=R) s h.l h.u
    (ZeroRead.holdDuo s h.f (by omega) (by omega)) ?_ ?_ ?_ ?_⟩
  · intro z u;unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  · intro z b t;have :=h.cap z b.1.1 t;have w:=b.1.2;unfold D at w;omega
  · rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.left
  rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact rv

#print axioms Gaps.edge
end
end Screen.DuoPass.FifthHigh.Shear
