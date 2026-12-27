import ZeroPassBranchGaps
namespace Screen.DuoPass.FifthHigh.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (h : Gaps a c k m j P)
include s h

theorem Gaps.a0 : P (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  rw [show 4*a=3*a+a by omega,h.q _ (by omega)];omega

theorem Gaps.drop :
    Answer a c P (4*a) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  let R := duo a c P (4*a) (3*a+1)
  have eq (z) (b:z≤a) : R (3*a+z) ↔ z≠1 ∧ z≠j ∧ z≠k+m ∧ z≠a := by
    unfold R;rw [duo_eq,h.q _ b];unfold Gone D;omega
  have a₀:=h.a0 s
  have one := (h.q 1 (by omega)).mpr (by omega)
  have cx (z) (p:R z) (b:4*a<z) : 4*a+k+j<z ∧ z<5*a-1 := by
    have :=h.cap _ p.1.1 b;have d:=p.2;unfold D at d;omega
  refine ⟨a₀,⟨one,by unfold D;omega⟩,paired (P:=R) s
    (ZeroRead.holdDuo s h.f (by omega) (by omega))
    ((eq 0 (by omega)).mpr (by omega)) (fun z=>((eq 1 (by omega)).mp z).1 rfl)
    (fun z l u=>(eq z (by omega)).mpr (by omega)) (by intro z p b;have :=cx z p b;omega)
    (Narrow.two (by omega) (by omega) (by omega) (by omega) a₀ one (by omega) (h.holes s) c)
    ?_ (iff_of_false (fun p=>p.1.2 (.inl rfl)) (fun p=>((eq _ (by omega)).mp p).2.2.1 rfl))
    (by intro p;have :=cx _ p (by omega);omega)⟩
  rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
    pop0 (l:=4*a+k+1) (by intro z v w p;have :=cx _ p (by omega);omega),Nat.zero_add,
    Rim.popAdd _ (j:=5*a-1) (by omega) (by omega),
    pop0 (l:=5*a-1) (by intro z v w p;have :=cx _ p (by omega);omega),Nat.add_zero,
    popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact h.right

theorem Gaps.high (l:4*a<x) (p:P x) :
    ∃ y, cut a c P x y ∧ Gaps a c k m j (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  rcases h.cap _ p l with d|⟨d,b⟩
  · obtain ⟨y,u,v,q,z⟩:=popOther l d p h.left
    obtain ⟨eq,_,ev⟩:=Narrow.upperPair l (by omega) u (by omega) p q z.symm c
    refine ⟨y,⟨q,by unfold D;omega⟩,h.l,h.u,ZeroRead.holdDuo s h.f (by omega) (by omega),
      fun t w=>(eq _ (by omega)).trans (h.q t w),fun t r=>h.cap t r.1.1,?_,?_⟩
    · have :=ev (4*a+1) (4*a+j) l d u v (by omega);have :=h.left;omega
    rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.right
  obtain ⟨y,u,v,q,z⟩:=popOther d b p h.right
  obtain ⟨eq,_,ev⟩:=Narrow.upperPair l (by omega) (by omega) (by omega) p q z.symm c
  refine ⟨y,⟨q,by unfold D;omega⟩,h.l,h.u,ZeroRead.holdDuo s h.f (by omega) (by omega),
    fun t w=>(eq _ (by omega)).trans (h.q t w),fun t r=>h.cap t r.1.1,?_,?_⟩
  · rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.left
  have :=ev (4*a+k+j+1) (5*a-1) d b u v (by omega);have :=h.right;omega

#print axioms Gaps.high
#print axioms Gaps.drop
end
end Screen.DuoPass.FifthHigh.Shear
