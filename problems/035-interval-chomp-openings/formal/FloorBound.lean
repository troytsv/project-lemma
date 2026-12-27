import GuardWall
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem quiet (s : Params a c r m) (sz : 6≤m) : Silent a c allPts (wall a m) := by
  exact fun _ h _ k q => guarded (plain a c) s sz h k q.2

theorem consecutive (a c : Nat) (hc : 7≤c) (sz : 3*(c-1)≤a) (oa : a%2=0) (oc : c%2=1) :
    Silent a c allPts (2*a+c-4) := by
  have s : Params a c (a-(c-1)) (c-1) :=
    ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega,by omega⟩
  rw [show 2*a+c-4=wall a (c-1) by unfold wall; omega]
  exact quiet s (by omega)

theorem entire (a c : Nat) (hc : 7≤c) (sz : 3*(c-1)≤a) (oa : a%2=0) (oc : c%2=1) :
    Loss a c off allPts :=
  recursion.mpr ⟨fun v => v,fun ⟨i,p,q⟩ =>
    tail (by omega) (consecutive a c hc sz oa oc) i ⟨p,q⟩⟩

#print axioms consecutive
#print axioms entire
end
end Layers
