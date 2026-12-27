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

theorem Pool.dry (z:¬P (4*a+k+2)) : Answer a c P (4*a-2) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e

  let R:=duo a c P (4*a-2) (4*a)
  have q:P (4*a-2):=by rw [show 4*a-2=3*a+(k+(m-1)) by omega,p.q _ (by omega)];omega
  have t:P (4*a):=by rw [show 4*a=3*a+a by omega,p.q _ (by omega)];omega
  have high (y) (l:4*a<y) (u:y<5*a): R y ↔ P y := by
    unfold R;rw [duo_eq];apply and_iff_left_of_imp;intro h;have :=p.cap _ h;unfold Gone D;omega
  have left (j) (l:1≤j) (u:j≤k+2) : Fork.xs a j R=pop P (4*a+1) (4*a+j) := by
    apply popEq;intro y a b;exact high _ (by omega) (by omega)
  have right (j) (l:2≤j) (u:j≤m) : Fork.tail a k j R=pop P (4*a+k+j+1) (5*a) := by
    apply popEq;intro y a b;exact high _ (by omega) b
  refine ⟨q,⟨t,by unfold D;omega⟩,Fork.More.Safe.loss (P:=R) s
    ⟨kept s.toSize p.f (by omega) (by omega),?_,
     Narrow.two (by omega) (by omega) (by omega) (by omega) q t (by omega) (p.even s) c,
     ?_,?_,by rw [right _ (by omega) (by omega)];exact p.right _ (by omega) (by omega),?_⟩⟩
  · intro j u;unfold R;rw [duo_eq,p.q _ (by omega)];unfold Gone D;omega
  · intro y h b
    have :=p.cap _ h.1.1
    have d : y≠4*a:=by intro v;exact h.2 (.inl v.symm)
    have y2 : y≠4*a+k+2:=by rintro rfl;exact z h.1.1
    have y3 : y≠4*a+k+3:=by rintro rfl;exact p.three h.1.1
    omega
  · rw [left _ (by omega) (by omega),← Nat.add_assoc]
    have h:=p.sum;have w:=p.right 2 (.inl rfl) (by omega)
    rw [Rim.popAdd _ (j:=4*a+k+2+1) (by omega) (by omega),grow _ (by omega),bit0 z] at h
    omega
  intro j b d
  by_cases one:j=1
  · left;rw [left _ b (by omega),pop0 (by intros;omega)]
  by_cases endj:m-2≤j
  · right;rw [right _ (by omega) d,pop0 (by intro v l r h;have :=p.cap _ h;omega)]
  by_cases ge:4≤j ∧ j%2=0
  · left;rw [left _ b (by omega)];exact p.left j (by omega) (by omega) (by omega)
  right;rw [right _ (by omega) d];exact p.right _ (by omega) (by omega)

#print axioms Pool.dry
end
end Screen.DuoPass.FifthHigh.Tide
