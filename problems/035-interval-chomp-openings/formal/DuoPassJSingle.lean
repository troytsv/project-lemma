import CoastPassIslandFinal
import CrestPassRail
namespace Screen.DuoPass.FifthHigh
open Interval Current.Wide.Arch Screen.Coast
noncomputable section
variable {a c k m j : Nat} {P : Board}

theorem single (s : Bounds a c k m) (lift : Narrow.NoX a c k m)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (jlo : 4≤j) (jhi : j+2≤m) (e : j%2=0)
    (x : P (4*a+j)) (gap : ¬P (3*a+(j+1)))
    (top : ∀ z,P z → 4*a<z → z=4*a+j ∨ (4*a+k<z ∧ z<5*a))
    (hs0 : hs a P%2=0) (ys1 : ys a k P%2=1)
    (full : ∀ t,1≤t → t≤m → P (3*a+(k+t))) : Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  refine Narrow.bothOdd s lift f q0
    (Narrow.Islands.down s f x (by omega) (by unfold D;omega)) ?_
    ⟨j+1,by omega,by omega,gap⟩ ⟨j,by omega,by omega,e,x,?_⟩ ?_ ys1 hs0 (.inr full)
  · intro z p;have :=top z p;unfold Narrow.segment;omega
  · intro r l u p;have :=top _ p (by omega);omega
  rw [popSingle (by omega) (by omega) x (by intro z l u p;have :=top _ p (by omega);omega)]

#print axioms single

end
end Screen.DuoPass.FifthHigh
