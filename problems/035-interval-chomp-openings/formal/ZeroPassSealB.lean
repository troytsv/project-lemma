import ZeroPassNorthCap
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem sealB (s : Bounds a c k n) (f : Room a c (3*a) P) (l : 4≤i) (u : i+2≤n)
    (_e : i%2=0) (q : ∀ t,t≤a → (P (3*a+t) ↔ t≠1 ∧ t≠i)) (_b : P (5*a))
    (top : ∀ y,P y → y≤4*a ∨ (4*a+k+i<y ∧ y≤5*a))
    (_o : pop P (4*a+k+1) (5*a)%2=1) : ¬goodAt a c off P (3*a-1) := by
  have :=s.offset;have :=s.l;have :=s.w;have :=s.sum
  have p0 := (q 0 (by omega)).mpr (by omega)
  have p1 : ¬P (3*a+1) := by rw [q 1 (by omega)];omega
  refine northCap (L:=i) (j:=2) s f p0 p1
    (fun t _ _=>(q _ (by omega)).mpr (by omega))
    ⟨by omega,by omega,(q _ (by omega)).mpr (by omega),fun t _ _=>by rw [q _ (by omega)];omega⟩
    (by omega) (by omega) (by omega) (by rw [q _ (by omega)];omega)
    (fun z _ _=>(q _ (by omega)).mpr (by omega))
    (fun z p _=>by have :=top _ p;omega) ?_
  unfold shortfall
  have b : CrestPass.hole a P i := by unfold CrestPass.hole;rw [q _ (by omega)];omega
  rw [Rim.popAdd _ (j:=i) (by omega) (by omega),
    popSingle (P:=CrestPass.hole a P) (x:=1) (by omega) (by omega) p1,
    popSingle (P:=CrestPass.hole a P) (x:=i) (by omega) (by omega) b]
  all_goals intro z _ _ d;unfold CrestPass.hole at d;rw [q _ (by omega)] at d;omega

#print axioms sealB

end
end Screen.DuoPass.FifthHigh
