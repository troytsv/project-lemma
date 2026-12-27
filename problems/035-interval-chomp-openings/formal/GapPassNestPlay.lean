import GapPassNestTip
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Nest
variable (s:Bounds a c k m) (v:Wave a c k m i P)
include s v

theorem Wave.lowQ (rule:Rule a c k m) (l:1≤j) (u:j≤m) : ¬goodAt a c off P (3*a+j):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=v.il;have :=v.iu;have :=v.ie
  by_cases g:j=1
  · subst j;exact v.start s
  by_cases matched:j≤i ∧ pop P (4*a+k+j+1) (5*a)%2=j%2
  · exact (v.stripTip s (by omega) matched.1 matched.2).reject
  by_cases two:j=2
  · subst j
    have odd:pop P (4*a+k+3) (5*a)%2=1:=by rw [show 4*a+k+3=4*a+k+2+1 by omega];omega
    have y3:P (4*a+k+3):=(v.fill.resolve_right (fun w=>by have :=w.2;omega)) _ (by omega) (by omega)
    rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
      popSingle (x:=4*a+k+3) (by omega) (by omega) y3 (by intros;omega)] at odd
    exact ((v.lowerPair s (j:=3) (by omega) (by omega) (.inr ⟨by omega,rfl⟩)).flip (by unfold D;omega)).reject
  by_cases branch:pop P (4*a+k+j+1) (5*a)%2=1 ∧ 4≤j ∨ pop P (4*a+k+j+1) (5*a)%2=0 ∧ j=3
  · exact (v.lowerPair s (by omega) u branch).reject
  have ev:pop P (4*a+k+j+1) (5*a)%2=0:=by omega
  by_cases b:j≤i
  · obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0)
    refine (rule (j:=t) (b:=t) v (by omega) (by omega) (.inl ⟨by omega,rfl⟩) ?_).reject
    rw [Dawn.laneTail s (by omega) (by omega) u P];exact ev
  by_cases h:j=i+1
  · subst j
    refine (rule (j:=i) (b:=m+1) v (by omega) (by omega) (.inr ⟨rfl,by omega,by omega⟩) ?_).reject
    unfold ys;rw [pop0 (by intro z l u g;exact g.2 (by unfold D;omega))]
  refine ((rule (j:=i) (b:=j) v (by omega) (by omega) (.inr ⟨rfl,by omega,by omega⟩) ?_).flip
    (by unfold D;omega)).reject
  rw [swapped,Dawn.laneTail s (by omega) (by omega) u P];exact ev

#check Wave.lowQ
#print axioms Wave.lowQ
end Nest
end
end Screen.DuoPass.Film
