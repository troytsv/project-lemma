import DuoPassJCenterEven
import DuoPassEmpty
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

open Layers

theorem baseGap (s : Params a c r m) (l : 10≤m) (w : 3*m≤r) (v : Screen.slot m i)
    (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1) (g : Flex a c m i j) :
    Loss a c off (puncture a c i j) := by
  have sz := bounds s l w
  have :=sz.sum;have :=sz.offset;have :=sz.e;have :=sz.w
  have f:=punctureRoom sz il ij u
  have d:=v;unfold Screen.slot at d
  have mem (z) := punctureEq (z:=z) sz il ij u
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,h⟩
  by_cases y : x≤3*a
  · exact Narrow.allLow sz f (by rw [mem _ (by omega)];omega)
      (by rw [mem _ (by omega)];omega) (by rw [mem _ (by omega)];omega) x y ⟨p,h⟩
  by_cases t : remains a c i x
  · exact (recursion.mp h).2 ⟨_,(flexStep s v il ij u p t).1,g x p t⟩
  have u' : x<5*a :=p.1.1
  have lo : x=3*a+1 ∨ 3*a+m<x := by
    apply Classical.byContradiction;intro b
    exact t ⟨5*a+1,by omega,by omega,by unfold D;omega⟩
  have hi : x≤4*a+1 := by
    apply Nat.le_of_not_gt;intro b
    exact t ⟨5*a+1,by omega,by omega,by unfold D;omega⟩
  rcases lo with rfl|lo
  · exact endCut sz il ij u o ⟨p,h⟩
  by_cases t' : x=4*a+1
  · subst x
    have t:=high sz il ij u o (by omega : m<m+1) (by omega) (by omega)
    rw [swapped] at t
    exact (recursion.mp h).2 ⟨3*a+(m+1),⟨by rw [mem _ (by omega)];omega,by unfold D;omega⟩,t⟩
  by_cases c' : x=4*a
  · subst x;exact center sz il ij u o d.2.2 ⟨p,h⟩
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases b : z≤a-c+j+1 ∨ (z-(a-c))%2=0
  · exact (recursion.mp h).2 ⟨4*a+1,⟨by rw [mem _ (by omega)];omega,by unfold D;omega⟩,
      high sz il ij u o (by omega) (by omega) b⟩
  rw [show 3*a+z=3*a+(a-c)+(z-(a-c)) by omega] at p h
  exact oddHigh sz il ij u o (by omega) (by omega) (by omega) ⟨p,h⟩

theorem finalGap (s : Params a c r m) (l : 10≤m) (w : 3*m≤r) (v : Screen.slot m i)
    (il : 4≤i) (ij : i<j) (u : j<m) (o : j%2=1) (g : Flex a c m i j)
    (a' : 1≤b) (b' : b<i) : Loss a c off (duo a c (loose a c i) (3*a+j) (5*a+b)) :=
  flexGap s v il ij u (baseGap s l w v il ij u o g) g a' b'

#print axioms baseGap
#print axioms finalGap

end
end Screen.DuoPass.Y.Jump

