import ZeroPassTiltLow
namespace Screen.DuoPass.FifthHigh.Slant
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem floor (sz : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (a0 : P (4*a))
    (qk : P (3*a+(k-1))) (cap : ∀ y, P y → 4*a<y → 4*a+k<y)
    (l : x≤3*a) (b : x≠3*a-1) : ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have g : Room a c (3*a+1) P := by
    refine ⟨f.toReady,?_⟩
    intro z v u
    by_cases h : z<3*a
    · exact f.haveAt _ v h
    rwa [show z=3*a by omega]
  by_cases h : x=3*a
  · subst x;exact (CoastPass.zero sz.toSize sz.e g (by omega)).reject
  by_cases t : x<2*a
  · intro p;exact g.clear sz.toSize (by omega) ⟨x,t,p⟩
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  have pair := CoastPass.pairD sz.toSize sz.e f (t:=1) (by omega) (by omega)
      (fun i h=>by rw [show i=0 by omega];exact q0)
  by_cases c0 : v=0
  · subst v;exact (CoastPass.basePair sz.toSize sz.e f).reject
  by_cases c1 : v=1
  · subst v;exact pair.reject
  by_cases cn : v=n
  · subst v;exact ((CoastPass.basePair sz.toSize sz.e f).flip (by unfold D;omega)).reject
  by_cases lo : v<n
  · exact Slant.reject sz f q0 q1 a0 cap (by omega) lo
  by_cases z : v≤k
  · exact (CoastPass.plain sz.toSize sz.e f (by omega) z).reject
  by_cases w : v=k+1
  · rw [w,←Nat.add_assoc];exact (pair.flip (by unfold D;omega)).reject
  rw [show v=k+(v-k) by omega]
  exact Interior.low sz f q0 q1 qk (by omega) (by omega)

#print axioms floor
end
end Screen.DuoPass.FifthHigh.Slant
