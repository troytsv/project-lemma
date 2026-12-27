import ZeroPassSeal
import CrestPassRail3
import CrestPassDark
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem close2 (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (_q2 : ¬P (3*a+2)) (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (cap : ∀ x,P x → 4*a≤x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (hm : ¬ P (3*a+(k+m))) :
    ¬goodAt a c off P (3*a-1) :=
  endGuard s f q0 q1 mid (fun x p l=>cap x p (by omega)) h ev
    (iff_of_false (fun p=>by have :=cap _ p (by omega);omega) hm)

theorem close3 (s : Bounds a c k m) (h : Shelf3 a c k m P) (night : Night a k m P) :
    ¬goodAt a c off P (3*a-1) :=
  endGuard s h.f h.zero h.first h.mid (fun x p l=>h.cap x p (by omega)) h.low h.high
    (iff_of_false (fun p=>by have :=h.cap _ p (by omega);omega) night)

theorem closeBoth (s : Bounds a c k m) : Last a c k m ∧ Last3 a c k m :=
  ⟨fun _ h=>close2 s h.f h.zero h.first h.second h.mid h.cap h.low h.high,
    fun _=>close3 s⟩

#print axioms closeBoth

end
end Screen.DuoPass.FifthHigh
