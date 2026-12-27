import ZeroPassTidePool
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (p : Pool a c k m P)
include s p

theorem Pool.home : Answer a c P (3*a+(k+3)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+(k+3)) (4*a)
  have high(z) (l:4*a<z) (u:z<4*a+k+3) : R z ↔ P z := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have a₀:P (4*a):=by rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨a₀,by unfold D;omega⟩,lowEnd (P:=R) s
    (kept s.toSize p.f (by omega) (by omega)) ?_ ?_ (fun h=>p.two h.1.1)
    (by rw [high _ (by omega) (by omega),high _ (by omega) (by omega)];exact p.twin s) ?_⟩
  · intro z u;unfold R;rw [duo_eq,p.q z u];unfold Gone D;omega
  · intro z h;have :=p.cap z h.1.1;have :=h.1.2;unfold D at this;omega
  rw [popEq (Q:=P) (by intro z b e;exact high _ (by omega) e)]
  have d:=p.sum;have h:=p.right 2 (.inl rfl) (by omega)
  rw [Rim.popAdd _ (j:=4*a+k+2+1) (by omega) (by omega)] at d
  rw [show 4*a+k+3=4*a+k+2+1 by omega];omega

theorem Pool.wet (z:P (4*a+k+2)) : Answer a c P (4*a-2) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (4*a-2) (3*a+1)
  have q:P (4*a-2):=by rw [show 4*a-2=3*a+(k+(m-1)) by omega,p.q _ (by omega)];omega
  have t:=(p.q 1 (by omega)).mpr (by omega)
  have lo (j) (u:j≤a) : R (3*a+j) ↔ j≠1 ∧ j≠k+(m-2) ∧ j≠k+(m-1) ∧ j≠k+m := by
    unfold R;rw [duo_eq,p.q _ u];unfold Gone D;omega
  have hi(y)(l:4*a<y)(u:y<5*a) : R y ↔ P y ∧ 4*a+k+2≤y := by
    unfold R;rw [duo_eq];unfold Gone D
    apply and_congr_right;intro h;have :=p.cap _ h;omega
  refine ⟨q,⟨t,by unfold D;omega⟩,shearOdd (P:=R) s (kept s.toSize p.f (by omega) (by omega))
    ((lo 0 (by omega)).mpr (by omega)) (by rw [lo _ (by omega)];omega)
    ((lo _ (by omega)).mpr (by omega)) (fun i l u=>(lo _ (by omega)).mpr (by omega))
    (by rw [show 4*a=3*a+a by omega,lo _ (by omega)];omega)
    (by intro t l u;rw [lo _ (by omega)];omega) ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) q t (by omega) (p.even s) c) ?_⟩
  · intro y h b;have :=p.cap _ h.1.1;have :=(hi _ b (by omega)).mp h;omega
  have d:=p.right 2 (.inl rfl) (by omega)
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+2+1) (by omega) (by omega),grow _ (by omega),
    bit1 ((hi _ (by omega) (by omega)).mpr ⟨z,Nat.le_refl _⟩),
    pop0 (l:=4*a+k+1) (by intro y b t h;have :=(hi y (by omega) (by omega)).mp h;omega),
    popEq (Q:=P) (by intro y l u;rw [hi _ (by omega) u,and_iff_left (by omega)])]
  omega

#print axioms Pool.home
#print axioms Pool.wet
end
end Screen.DuoPass.FifthHigh.Tide
