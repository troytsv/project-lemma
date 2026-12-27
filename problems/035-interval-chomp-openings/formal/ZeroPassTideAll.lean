import ZeroPassTideDry
import ZeroPassTideRight
import ZeroPassTideHome
import ZeroPassTideLeft
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (p : Pool a c k m P)
include s p

theorem Pool.loss (guard:Film.High.NestLaw a c k m) : Loss a c off P := by
  induction n:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e

    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    by_cases l:x≤3*a
    · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega))
        ((p.q _ (by omega)).mpr (by omega)) ((p.q _ (by omega)).mpr (by omega)) _ l ⟨h,d⟩
    by_cases w:4*a<x
    · obtain ⟨y,b,z⟩:=p.again s h w
      have :=p.cap x h
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) h
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp d).2 ⟨y,b,ih _ (n ▸ dec) z rfl⟩
    by_cases a0:x=4*a
    · subst x;exact ((p.home s).flip (by unfold D;omega)).reject ⟨h,d⟩
    by_cases late:x=4*a-2
    · subst x;by_cases z:P (4*a+k+2)
      · exact (p.wet s z).reject ⟨h,d⟩
      exact (p.dry s z).reject ⟨h,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    have :=(p.q j (by omega)).mp h
    by_cases one:j=1
    · subst j;exact ((p.rightMoves s guard (i:=2) (by omega) (by omega) (.inl rfl)).flip
        (by unfold D;omega)).reject ⟨h,d⟩
    by_cases sm:j≤m-4
    · by_cases r:j=2 ∨ j%2=1
      · exact (p.rightMoves s guard (by omega) sm r).reject ⟨h,d⟩
      exact (p.lowerPair s (by omega) sm (by omega) (j:=m) (.inl rfl)).reject ⟨h,d⟩
    by_cases mid:j≤k+2
    · exact (p.clear s (by omega) mid).reject ⟨h,d⟩
    by_cases three:j=k+3
    · subst j;exact (p.home s).reject ⟨h,d⟩
    let i:=j-k-(j-k)%2
    have li:4≤i:=by unfold i;omega
    have ui:i≤m-4:=by unfold i;omega
    exact ((p.lowerPair s li ui (by unfold i;omega) (j:=j) (by unfold i;omega)).flip
      (by unfold D;omega)).reject ⟨h,d⟩

#print axioms Pool.loss
end
end Screen.DuoPass.FifthHigh.Tide
