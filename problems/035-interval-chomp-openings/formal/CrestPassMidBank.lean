import CrestPassMidRidge
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh
structure Bank (a c k m : Nat) (P : Board)  : Prop extends Ridge a c k m P where
  cap : ∀ z,P z → z≤5*a+1
  sync : P (5*a) ↔ P (5*a+1)
  active : P (4*a+m)
  mid : P (4*a+m+1)
  second : P (4*a+k+2)
  skip : ¬P (4*a+k+3)
  parity : Fork.tail a k 3 P%2=0
  sep : Fork.Separate a k m P

variable (s : Bounds a c k m) (h : Bank a c k m P)
include s h

theorem Bank.opening (no:¬P (5*a)) : Answer a c P (4*a+1) (4*a+3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (4*a+1) (4*a+3)
  have stop(z) (q:R z): z<5*a:=by
    have :=h.cap _ q.1.1;have b:=q.1.2;unfold D at b
    by_cases e:z=5*a
    · subst z;exact False.elim (no q.1.1)
    omega
  have skin : Narrow.Shore.Lower a c R:=by
    refine ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),fun z l u=>
      ⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,
      fun z l u=>⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z q;have :=stop _ q;have g:=q.1.2;unfold D at g;omega
  have prefixEq (u) (l : 4*a+3<u) (b:u≤5*a) : pop R (4*a+2) u+2 = pop P (4*a+1) u:=by
    have d:=dropTwo (a:=a) (c:=c) (l:=4*a+1) (b:=u) h.head h.third (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    change pop R _ _ + 2 = _ at d
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),pop0
      (by intro z l u p;have g:=p.1.2;unfold D at g;omega),Nat.zero_add] at d
    exact d
  unfold R at prefixEq
  refine ⟨h.head,⟨h.third,by unfold D;omega⟩,Narrow.Shore.Lower.aligned s skin
    ⟨_,by omega,by omega,⟨⟨h.mid,by unfold D;omega⟩,by unfold D;omega⟩⟩ ?_ ?_⟩
  · rw [grow _ (by omega),bit0 (show ¬R (5*a) from fun p=>no p.1.1)]
    have :=prefixEq (5*a) (by omega) (by omega);have :=h.sum;omega
  intro j l u
  by_cases g:j≤3
  · left;rw [pop0 (by intro z l u q;obtain rfl : z=4*a+2:=(by omega);exact h.miss q.1.1)]
  rcases h.sep j (by omega) u with b|b
  · left;unfold Fork.xs at b;have :=prefixEq (4*a+j) (by omega) (by omega);omega
  right
  rw [grow _ (by omega),bit0 (show ¬R (5*a) from fun p=>no p.1.1),Nat.add_zero,
    popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact b

theorem Bank.last : ¬goodAt a c off P (4*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases e:P (5*a-1)
  · apply (h.highH s _).reject
    have p:=h.parity;unfold Fork.tail at p
    have g:pop P (4*a+k+3+1) (5*a-1) + 1 = pop P (4*a+k+3+1) (5*a):=by
      conv => rhs;arg 3;rw [show 5*a=5*a-1+1 by omega]
      rw [grow _ (by omega),bit1 e]
    rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),grow _ (by omega),bit0 h.skip,
      show 4*a+k+3=4*a+k+2+1 by omega,grow _ (by omega),bit1 h.second,pop0 (by intros;omega)]
    rw [show 4*a+k+2+1=4*a+k+3 by omega];omega
  let R:=duo a c P (4*a-1) (4*a)
  have eq (z) (l:4*a<z) (u:z<5*a) : R z ↔ P z:=by
    by_cases v:z=5*a-1
    · subst z;exact iff_of_false (fun p=>e p.1.1) e
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  apply Answer.reject (y:=4*a)
  apply h.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega)
  apply Slant.Frame.loss (P:=R) s
  refine ⟨CrestPass.kept s.toSize h.room (by omega) (by omega),?_,?_,?_,?_,?_,?_⟩
  · intro j u;unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold D;omega
  · intro z p l;have :=h.cap _ p.1.1;have v:=p.2;have w:=p.1.2;unfold D at v w;omega
  · rw [popEq (Q:=P) (by intro z l u;exact eq _ (by omega) u)];exact h.sum
  · unfold Fork.xs;rw [popEq (Q:=P) (by intro z l u;exact eq _ (by omega) (by omega))];exact h.pre
  · unfold Fork.tail
    rw [popEq (Q:=P) (by intro z l u;exact eq _ (by omega) u),Rim.popAdd _ (j:=4*a+k+3+1)
      (by omega) (by omega),pop0 (by intro z l u q;obtain rfl : z=4*a+k+3:=(by omega);exact h.skip q),Nat.zero_add]
    exact h.parity
  intro j l u
  unfold Fork.xs Fork.tail
  rw [popEq (Q:=P) (by intro z l u;exact eq _ (by omega) (by omega)),
    popEq (P:=R) (Q:=P) (by intro z l u;exact eq _ (by omega) u)]
  exact h.sep _ l u

#print axioms Bank.opening
#print axioms Bank.last

end
end Screen.DuoPass.Middle
