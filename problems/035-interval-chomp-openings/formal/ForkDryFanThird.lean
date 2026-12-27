import ForkDryFanNoTop
import ForkDryFanLoss
import ZeroPassBranchDone
namespace Screen.DuoPass.FifthHigh.Third
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000


structure Gaps (a c k m j : Nat) (P : Board) : Prop where
  l : j=3
  u : j≤m-3
  f : Room a c (3*a) P
  q : ∀ i,i≤a → (P (3*a+i) ↔ i≠j ∧ i≠k+m)
  cap : ∀ z,P z → 4*a<z → z<4*a+j ∨ 4*a+k+j<z ∧ z<5*a-1
  left : pop P (4*a+1) (4*a+j)%2=0
  right : pop P (4*a+k+j+1) (5*a-1)%2=0

variable (s : Bounds a c k m) (h : Gaps a c k m j P)
include s h

theorem Gaps.holes : hs a P%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  unfold hs
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
    pop0 (l:=1) (r:=2) (by intro z l u p;exact p ((h.q _ (by omega)).mpr (by omega))),
    CrestPass.countTwo (i:=j) (x:=k+m) (by omega) (by omega) (by omega) (by omega) (by omega)]
  intro z l u
  rw [CrestPass.hole,h.q _ (by omega)]
  omega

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

theorem Gaps.edge (d : Shear.Odd a c k m) : ¬goodAt a c off P (4*a-2) := by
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
  refine ⟨p,⟨h.a0 s,by unfold D;omega⟩,shearDryLow (P:=R) s (by omega) h.u
    (ZeroRead.holdDuo s h.f (by omega) (by omega)) ?_ ?_ ?_ ?_⟩
  · intro z u;unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  · intro z b t;have :=h.cap z b.1.1 t;have w:=b.1.2;unfold D at w;omega
  · rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact h.left
  rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact rv

theorem Gaps.one (d : Slant.Last a c k m) (l : 2≤i) (u : i<j) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.l;have :=h.u
  let R:=duo a c P (3*a+i) (3*a+1)
  refine ⟨(h.q _ (by omega)).mpr (by omega),⟨(h.q 1 (by omega)).mpr (by omega),
    by unfold D;omega⟩, FanFifth.WideSplit.Lake.loss (P:=R) (i:=j) (j:=i) s d
      ⟨by omega,l,u,ZeroRead.holdDuo s h.f (by omega) (by omega),?_,?_,?_,?_⟩⟩
  · intro z v
    have r:R (4*a):=⟨⟨h.a0 s,by unfold D;omega⟩,by unfold D;omega⟩
    rw [and_iff_left r];unfold R;rw [duo_eq,h.q z (by omega)];unfold Gone D;omega
  · intro z p
    by_cases v:z≤4*a
    · exact .inl v
    have :=h.cap z p.1.1 (by omega);have w:=p.2;unfold D at w;omega
  · rw [show 4*a+k+m=5*a-1 by omega,popEq (Q:=P)]
    · exact h.right
    intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  exact ⟨⟨h.a0 s,by unfold D;omega⟩,by unfold D;omega⟩

#print axioms Gaps.one
#print axioms Gaps.edge
end
end Screen.DuoPass.FifthHigh.Third

