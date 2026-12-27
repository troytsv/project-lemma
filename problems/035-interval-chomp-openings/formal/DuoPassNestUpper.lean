import DuoPassNestEven
import GapPassHome
import GapPassNestPlay
import CoastPassEarly
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

namespace Wave
variable (s:Bounds a c k m) (h:Wave a c k m i P)
include s h


theorem high (l:m<j) (u:j<a) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  by_cases early:j≤k+i+1
  · have e:ys a k (duo a c P (3*a+(i+1)) (3*a+j))%2=0:=by
      unfold ys;rw [pop0 (by intro z l u v;have :=v.1.2;have :=v.2;unfold D at *;omega)]
    exact ((rule s h h.il h.ie (.inr ⟨rfl,by omega,early⟩) e).flip (by unfold D;omega)).reject
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤j)
  by_cases e:pop P (4*a+k+3) (4*a+k+r)%2=0
  case neg => exact (h.oddH s (by omega) (by omega) (by omega : pop P (4*a+k+3) (4*a+k+r)%2=1)).reject
  by_cases b:pop P (4*a+k+3) (5*a)%2=0
  · exact (h.evenH s (by omega) (by omega) e b).reject
  have fill:=h.fill.resolve_right (fun g=>b g.2)
  by_cases ev:r%2=1
  · exact highLoose s h.f h.a0 (by omega) h.iu h.ie h.head h.miss
      (fill _ (by omega) (by omega)) h.cap (by omega) (by omega) ev
  have wide : i+4≤r:=by
    apply Classical.byContradiction;intro w
    rw [popfull (by intro z l u;exact fill _ (by omega) (by omega))] at e;omega
  let R:=duo a c P (3*a+(i+1)) (3*a+(k+r))
  have y : ys a k R%2=1:=by
    rw [Rim.popAdd P (j:=4*a+k+i+2) (by omega) (by omega),
      popfull (by intro z l u;exact fill _ (by omega) (by omega))] at e
    unfold ys
    rw [Rim.popAdd R (j:=4*a+k+i+2) (by omega) (by omega),pop0 (by
      intro z l u p;exact p.1.2 (by unfold D;omega)),Nat.zero_add,
      Rim.popAdd R (j:=4*a+k+r) (by omega) (by omega),pop0 (l:=4*a+k+r) (by
      intro z l u p;exact p.2 (by unfold D;omega)),Nat.add_zero,
      popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    omega
  exact ((h.foundry s h.il h.ie (.inr ⟨⟨rfl,r,rfl,wide,by omega,by omega⟩,y⟩)).flip
    (by unfold D;omega)).reject
end Wave
#print axioms Wave.high
end Nest
end
end Screen.DuoPass.Film
