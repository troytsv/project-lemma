import ZeroPassAimCheck
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable {L : Nat}

/-- The cut at the last N absorbs both end cells even if both were present. -/
theorem northCap (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (allH : ∀ t,1≤t → t<m → P (3*a+(k+t)))
    (h : Head a j P) (early : j<m)
    (low : 2≤L) (up : L≤m-2) (miss : ¬P (3*a+L))
    (aft : ∀ z, L<z → z≤k → P (3*a+z))
    (cap : ∀ x, P x → 4*a<x → 4*a+k+L<x ∧ x≤5*a)
    (e : shortfall a P m%2=0) : ¬goodAt a c off P (3*a-1) := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w
  let R := cut a c P (3*a-1)
  have same (z) (u : z<k+m) : R (3*a+z) ↔ P (3*a+z) := by
    unfold R cut D; exact and_iff_left (by omega)
  have g : High a c k m 1 L R := by
    refine ⟨f.toReady.keep s.toSize (by omega),by omega,⟨q0,by unfold D;omega⟩,
      fun p=>q1 p.1,low,up,fun p=>miss p.1,
      fun z l u=>(same z (by omega)).mpr (aft _ l u),?_,?_,?_,?_⟩
    · intro z u
      unfold R cut
      rw [and_iff_right (f.haveAt _ (by omega) (by omega))]
      unfold D; omega
    · intro z l u
      constructor
      · intro t; have :=t.2;unfold D at this;omega
      intro v
      exact (same _ (by omega)).mpr (allH z l (by omega))
    · intro z p u
      have :=p.2;unfold D at this
      have :=cap z p.1 (by omega)
      omega
    unfold shortfall at e ⊢
    rwa [popEq (P:=CrestPass.hole a R) (Q:=CrestPass.hole a P) (fun z _ u=>not_congr (same z (by omega)))]
  have hh : Head a j R :=
    ⟨h.even,h.pos,(same _ (by omega)).mpr h.live,fun i l u p=>h.holes _ l u p.1⟩
  exact fun t=>(Interval.recursion.mp t.2).2 ⟨_,shoot s g (fun _=>⟨hh,early⟩)⟩

#print axioms northCap

end
end Screen.DuoPass.FifthHigh.ZeroRead
