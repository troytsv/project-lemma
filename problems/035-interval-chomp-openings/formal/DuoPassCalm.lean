import DuoPassSand
import DuoPassShellLoss
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

structure Calm (a c k n r : Nat) (P : Board) : Prop extends Lower a c P where
  mid : ∀ z, 4*a+n<z → z<4*a+k+2 → ¬P z
  xl : 2≤r
  xu : r≤n
  even : r%2=0
  xp : P (4*a+r)
  minX : ∀ j, 2≤j → j<r → ¬P (4*a+j)
  left : pop P (4*a+2) (4*a+n+1)%2=1

namespace Calm
theorem turn (h : Calm a c k n r P) (s : Bounds a c k n)
    (lo : 2≤j) (hi : j≤r) (jx : j<x) (u : x≤n+1)
    (right : pop P (4*a+k+j+1) (4*a+k+x)%2=0) :
    ¬goodAt a c off P (3*a+(k+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.xu
  let R:=duo a c P (3*a+(k+x)) (3*a+j)
  have l:=h.q (3*a+(k+x)) (by omega) (by omega)
  have y:=h.q (3*a+j) (by omega) (by omega)
  have full (z) (b : 3*a≤z) (t : z<3*a+(k+x)) (v : z≠3*a+j) : R z :=
    ⟨⟨h.q z b (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  rintro ⟨_,g⟩
  apply (recursion.mp g).2
  refine ⟨_,⟨y,by unfold D;omega⟩,bothFree (P:=R) s (pureY s)
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (full _ (by omega) (by omega) (by omega)) (full _ (by omega) (by omega) (by omega)) ?_ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) l y (by omega) h.opening c)
    (fun _ l u=>full _ (by omega) (by omega) (by omega)) ⟨j,lo,by omega,fun p=>p.2 (.inl rfl)⟩⟩
  · intro z p;have :=h.cap z p.1.1;have b:=p.1.2;have d:=p.2;unfold D at b d
    omega
  · rw [pop0 (by
      intro z l u p;have d:=p.2;unfold D at d
      obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
      exact h.minX m (by omega) (by omega) p.1.1)]
  rw [Gap.add R (by omega : 4*a+k+1≤4*a+k+j+1) (by omega),
      pop0 (by intro z l u p;exact p.2 (by unfold D;omega)),Nat.zero_add,
      Gap.add R (by omega : 4*a+k+j+1≤4*a+k+x) (by omega),
      pop0 (l:=4*a+k+x) (by intro z l u p;exact p.1.2 (by unfold D;omega)),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  exact right

theorem finish (h : Calm a c k n r P) (s : Bounds a c k n)
    (far : r+1<n) (last : P (4*a+k+n))
    (base : ∀ z, 4*a+k+2≤z → z<4*a+k+n → ¬P z) :
    ¬goodAt a c off P (3*a+(k+(n+1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.xl
  let R:=duo a c P (3*a+(k+(n+1))) (3*a+(r+1))
  have l:=h.q (3*a+(k+(n+1))) (by omega) (by omega)
  have y:=h.q (3*a+(r+1)) (by omega) (by omega)
  have full (z) (b : 3*a≤z) (t : z<4*a) (v : z≠3*a+(r+1)) : R z :=
    ⟨⟨h.q z b (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  rintro ⟨_,g⟩
  apply (recursion.mp g).2
  refine ⟨_,⟨y,by unfold D;omega⟩,bothOddBound (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (full _ (by omega) (by omega) (by omega)) (full _ (by omega) (by omega) (by omega)) ?_
    ⟨r+1,by omega,by omega,fun p=>p.2 (.inl rfl)⟩
    ⟨r,h.xl,(by omega),h.even,⟨⟨h.xp,by unfold D;omega⟩,by unfold D;omega⟩,
      fun j l u p=>h.minX _ l u p.1.1⟩ ?_ ?_
    (two (by omega) (by omega) (by omega) (by omega) l y (by omega) h.opening c)
    (.inr (fun z l u=>full _ (by omega) (by omega) (by omega)))⟩
  · intro z p;have :=h.cap z p.1.1;have b:=p.1.2;have d:=p.2;unfold D at b d
    unfold segment;omega
  · rw [popSingle (by omega) (by omega)
      (show R (4*a+r) from ⟨⟨h.xp,by unfold D;omega⟩,by unfold D;omega⟩)]
    intro z l u p;have d:=p.2;unfold D at d
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    by_cases b : j<r
    · exact False.elim (h.minX _ (by omega) b p.1.1)
    omega
  rw [popSingle (by omega) (by omega)
    (show R (4*a+k+n) from ⟨⟨last,by unfold D;omega⟩,by unfold D;omega⟩)]
  intro z l u p;have d:=p.2;unfold D at d
  apply Nat.le_antisymm (by omega)
  exact Nat.le_of_not_gt (fun b=>base _ (by omega) b p.1.1)

#print axioms finish
end Calm

end Shore
end
end Screen.Coast.Narrow
