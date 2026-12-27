import CoastPassIslandFinal
import CoastPassExitA
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

structure Shell (a c k n r t : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j,j≤k+t → P (3*a+j)
  d : pop (CrestPass.hole a P) 1 (a+1)%2=0
  cap : ∀ z,P z → z≤4*a ∨ (4*a+2≤z ∧ z≤4*a+n) ∨ z=4*a+k+t
  xl : 2≤r
  xu : r≤n
  even : r%2=0
  xp : P (4*a+r)
  minX : ∀ j,2≤j → j<r → ¬P (4*a+j)
  tl : 2≤t
  tu : t≤n
  sep : t=2 ∨ r<t
  yp : P (4*a+k+t)
  left : pop P (4*a+2) (4*a+n+1)%2=1

namespace Shell

theorem q0 (h : Shell a c k n r t P) : P (3*a) := h.q 0 (by omega)
theorem q1 (h : Shell a c k n r t P) : P (3*a+1) := h.q _ (by have :=h.tl;omega)

theorem wide (h : Shell a c k n r t P) (s : Bounds a c k n)
    (p : P x) (l : 4*a+2≤x) (u : x≤4*a+n) :
    Answer a c P x (4*a+k+t) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.tl;have :=h.tu
  let y:=4*a+k+t
  let R:=duo a c P x y
  have e (z) (b : z≤4*a) : R z ↔ P z :=
    ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D y;omega⟩⟩
  have eq : pop (CrestPass.hole a R) 1 (a+1)=pop (CrestPass.hole a P) 1 (a+1) := by
    apply popEq;intro z l u;exact not_congr (e _ (by omega))
  refine ⟨p,⟨h.yp,by unfold D;omega⟩,xEven (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by unfold y;omega))
    ((e _ (by omega)).mpr h.q0) ((e _ (by omega)).mpr h.q1) ?_ ?_ (by rw [eq];exact h.d) ?_⟩
  · intro z q;rcases h.cap z q.1.1 with v|v|v
    · exact .inl v
    · exact .inr v
    exact False.elim (q.2 (.inl v.symm))
  · have b:=popDrop (Q:=R) l (by omega : x<4*a+n+1) p
      (by intro z l u;unfold R duo cut D y;simp only [and_assoc];apply and_congr_right;intro _;omega)
    have :=h.left;omega
  rw [pop0 (by intro z l u q;exact q ((e _ (by omega)).mpr (h.q _ (by omega))))]
  omega

theorem empty (h : Shell a c k n r t P) (s : Bounds a c k n)
    (l : 3*a+2<x) (u : x≤3*a+k+t) (p : P x) (v : 3*a+t≤x) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.tl;have :=h.tu
  have q:=h.q 2 (by omega)
  rintro ⟨_,g⟩
  apply (recursion.mp g).2
  refine ⟨_,⟨q,by unfold D;omega⟩,bare s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩ ?_
    (.inl ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩)
    (two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c) ?_⟩
  · intro z t;have :=h.cap _ t.1.1;have g:=t.1.2;have d:=t.2;unfold D at g d;omega
  apply maxTwo (i:=x-3*a) (j:=x-3*a)
  intro z l u t;by_cases e : z=x-3*a
  · exact .inl e
  exact False.elim (t ⟨⟨h.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem small (h : Shell a c k n r t P) (s : Bounds a c k n)
    (l : 2≤j) (u : j≤n) (e : pop P (4*a+2) (4*a+j)%2=0) :
    ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.tl;have :=h.tu
  let R:=duo a c P (3*a+j) (3*a+(n+1))
  have p:=h.q j (by omega)
  have q:=h.q (n+1) (by omega)
  rintro ⟨_,g⟩
  apply (recursion.mp g).2
  refine ⟨_,⟨q,by unfold D;omega⟩,xEven (P:=R) s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c) ?_⟩
  · intro z p;have :=h.cap _ p.1.1;have :=p.2;unfold D at this;omega
  · rw [Gap.add R (by omega : 4*a+2≤4*a+j) (by omega),
        pop0 (l:=4*a+j) (by intro z l u p;have :=p.1.2;unfold D at this;omega),Nat.add_zero,
        popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact e
  apply maxTwo (i:=n+1) (j:=n+1)
  intro z l u t;by_cases e : z=n+1
  · exact .inl e
  exact False.elim (t ⟨⟨h.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
#print axioms small
end Shell

end Shore
end
end Screen.Coast.Narrow
