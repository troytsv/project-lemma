import CrestPassShadePlay
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Screen.Coast Screen.DuoPass.FifthHigh
variable {a c k m i r : Nat} {P : Board}

theorem shaded (s : Bounds a c k m) (f : Room a c (3*a) P)
    (il : 4≤i) (ie : i%2=0) (l : i+4≤r) (u : r<m) (e : r%2=0)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (low : ∀ j, 2≤j → j<i → j%2=0 → (P (3*a+j) ↔ P (3*a+j+1)))
    (high : ∀ j, i≤j → j<a → (P (3*a+j) ↔ j≠i+1 ∧ j≠k+r))
    (cap : ∀ z, P z → 4*a≤z → 4*a+k+(i+1)<z ∧ z<4*a+k+r)
    (_d : hs a P%2=0) (y : ys a k P%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let Q : Board := fun j => if j<i then P (3*a+j) else j≠i+1
  have g (j) (v : j≤m) : P (3*a+k+j) ↔ j≠r := by
    rw [Nat.add_assoc,high _ (by omega) (by omega)];omega
  have ru : Shade.Run Q i := by
    refine ⟨il,ie,by simpa [Q,show 0<i by omega] using q0,by simpa [Q,show 1<i by omega] using q1,?_,?_⟩
    · intro j l u e;simpa [Q,u,show j+1<i by omega,Nat.add_assoc] using low _ l u e
    intro j l;simp [Q,Nat.not_lt.mpr l]
  refine Shade.State.loss s (Q:=Q) (h:=r) (r:=m)
    ⟨f.toReady,Nat.le_refl _,⟨by omega,by omega,e,s.e,fun p=>(g _ (by omega)).mp p rfl,?_,?_⟩,
    ?_,ru,l,?_,by intros;omega,?_,y⟩
  · intro j a b;exact (g _ (by omega)).mpr (by omega)
  · intro j l u d;rw [g _ u,g _ (by omega)];omega
  · intro j a b;exact iff_of_true (f.haveAt _ a b) (by omega)
  · intro j v
    by_cases b : j<i
    · simp [Q,b]
    rw [ru.hi _ (by omega),high _ (by omega) (by omega)];omega
  intro x p g;have :=cap x p g;omega

#print axioms shaded
end Screen.DuoPass.Film
