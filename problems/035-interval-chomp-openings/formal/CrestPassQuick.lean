import CrestPassShape
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem small (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k)
    (h : Shape a c k n i j P) (e : i=1) : Loss a c off P := by
  have :=sz.big;have :=sz.offset;have :=sz.sum;have :=h.flag;have :=h.ij
  refine syncLanding (x:=1) sz ev w h.f ?_ ?_ ?_ (h.same (by omega)) h.hi h.ij
    (by omega) h.flag ?_ (.inl ⟨e,rfl⟩)
  · exact (h.q 0 (by omega)).mpr (by omega)
  · intro p;have :=(h.q 1 (by omega)).mp p;omega
  · intro y p
    apply Nat.le_of_not_gt
    intro g
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
    have :=h.bound t p;omega
  intro z l u
  rw [hole,h.q _ (by omega)]
  omega

def Easy (n k j x : Nat) :=
  j ≠ k+n ∨ ((x%2=0 ∨ n≤x) ∧ x≠k+(n-1))

theorem quick (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k)
    (h : Shape a c k n i j P) (lo : 3≤i)
    (l : 2≤x) (u : x<k+n) (e : Easy n k j x)
    (p : P (3*a+x)) : Answer a c P (3*a+x) (3*a+1) := by
  have :=sz.big;have :=sz.offset;have :=sz.sum;have :=h.flag;have :=h.ij
  have :=h.hi; have :=h.up
  have one : P (3*a+1) := (h.q _ (by omega)).mpr (by omega)
  have px :=(h.q _ (by omega)).mp p
  refine ⟨p,⟨one,by unfold D;omega⟩,?_⟩
  let R := duo a c P (3*a+x) (3*a+1)
  have f : Room a c (3*a) R := kept sz h.f (by omega) (by omega)
  have cap (y) (v : R y) : y≤4*a := by
    apply Nat.le_of_not_gt
    intro t
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt t)
    have y:=h.bound _ v.1.1
    exact v.2 (by unfold D;omega)
  have q0 : R (3*a) := ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : ¬R (3*a+1) := fun v=>v.2 (.inl rfl)
  have a0 : R (4*a) ↔ P (4*a) := by
    exact ⟨fun z=>z.1.1,fun z=>⟨⟨z,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have top : R (3*a+(k+n)) ↔ P (3*a+(k+n)) := by
    exact ⟨fun z=>z.1.1,fun z=>⟨⟨z,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have val (z : Nat) (l : 2≤z) (u : z<k+n) :
      hole a R z ↔ z=i ∨ z=j ∨ z=x := by
    simp only [hole,R,duo,cut,h.q _ (by omega : z<a),D]; omega
  by_cases t : j=k+n
  · have iq : i=n-1 := by omega
    unfold Easy at e
    have hn : ¬P (3*a+(k+n)) := by
      intro d;have :=(h.q _ (by omega : k+n<a)).mp d;omega
    refine mismatch sz ev w f q0 q1 cap (a0.mpr (h.lone t))
      (by rw [Nat.add_assoc];exact mt top.mp hn)
      ((val _ (by omega) (by omega)).mpr (by omega)) ?_ ?_ ?_
    · rw [Nat.add_assoc]
      exact Classical.byContradiction fun g=>by
        have :=(val _ (by omega : 2≤k+(n-1)) (by omega)).mp g;omega
    · exact countTwo (by omega) (by omega) l u (Ne.symm px.1) (by
        intro z a b;rw [val z a b];omega)
    intro z d r g
    exact Classical.byContradiction fun v=>by
      have :=(val z (by omega) (by omega)).mp v;omega
  exact syncLanding sz ev w f q0 q1 cap (a0.trans ((h.same t).trans top.symm)) h.hi h.ij
    (by omega) h.flag val (.inr ⟨lo,l,u,px.1,px.2.1⟩)
#print axioms small
#print axioms quick
end
end Current.Wide.Arch.CrestPass
