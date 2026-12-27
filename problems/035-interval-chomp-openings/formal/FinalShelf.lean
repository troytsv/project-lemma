import FinalShelfLift
namespace Screen.DuoPass.FifthHigh
open Interval Current.Wide.Arch

theorem shelf {a c k m : Nat} {P : Board}
    (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (mid : ∀ j, m<j → j≤k → P (3*a+j))
    (cap : ∀ x, P x → 4*a≤x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (hm : ¬P (3*a+(k+m))) (h1 : P (3*a+(k+(m-1))))
    (hh : ∃ i, 1≤i ∧ i<m-1 ∧ ¬P (3*a+(k+i)))
    (firstP : ∃ j, 2≤j ∧ j≤m ∧ j%2=0 ∧ P (3*a+j) ∧ ∀ t, 1≤t → t<j → ¬P (3*a+t))
    (pe : pop (CrestPass.hole a P) 1 (m+1)%2=0)
    (noV : ¬ Loss a c off (duo a c P (3*a-1) (3*a+(m+1)))) :
    Loss a c off (duo a c P (3*a-1) (4*a-2)) := by
  obtain ⟨j,b,r,e,p,g⟩ := firstP
  have src : UpperShelf.Source a c k m j P :=
    ⟨f,q0,mid,cap,h,hm,h1,hh,⟨b,e,p,g⟩,r⟩
  exact src.lift s ev pe noV

#print axioms shelf
end Screen.DuoPass.FifthHigh

