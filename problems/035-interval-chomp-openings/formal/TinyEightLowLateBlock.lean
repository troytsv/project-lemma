import TinyEightLowLateCount
import EightHeadUEarly
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000


namespace Shape
variable (s:Shape a g b y P)
include s
theorem eraseU (l:8≤i) (r:i<a-(2*g-3)) :
    ¬goodAt a 8 (Regular.mark a g) P (a+i) := by
  intro h
  obtain ⟨lo,o,hg,t⟩:=s.range
  have ne:= (s.floor _ (by omega)).mp h.1
  obtain ⟨j,le,ri,k,m⟩:∃ j,14≤j ∧ j≤a-(2*g-3) ∧ i<j ∧
      (pop P a (a+j))%2=1 ∧ (min i y+7-j)%2=0 := by
    by_cases x:i<y
    · by_cases e:i%2=0
      · exact ⟨y,by omega,by omega,x,by rw [s.upCount (by omega),ite_eq_left (Nat.le_refl y)];omega,by omega⟩
      exact ⟨y+1,by omega,by omega,by omega,by rw [s.upCount (by omega),ite_eq_right (by omega)];omega,by omega⟩
    exact ⟨a-(2*g-3),by omega,by omega,r,by rw [s.upCount (by omega),ite_eq_right (by omega)];omega,by omega⟩
  have u: j≤a-g:=by omega
  have e:=Rim.dPop (a:=a) (c:=8) (by omega) (by omega:a≤a+i) (by omega:a+i<a+j) h.1
  have stock : ∀ z,z<a+8→cut a 8 P (a+i) z :=
    fun z q=>⟨s.full _ (by omega),by unfold D;omega⟩
  apply (recursion.mp h.2).2
  refine ⟨j,(Regular.counts lo o hg stock le u).mpr ⟨by omega,?_⟩⟩
  have bound (x) (e:2*a+(j-7)≤x) (w:x<2*a+j) :
      (cut a 8 P (a+i) x ↔ x<2*a+min i y) := by
    constructor
    · rintro ⟨p,q⟩
      have :=s.cap x p;unfold D at q;omega
    intro q
    refine ⟨?_,by unfold D;omega⟩
    by_cases b:x<2*a+(y-1)
    · exact s.middlePt (by omega) b
    rw [show x=2*a+(y-1) by omega]
    exact s.last (by omega)
  by_cases er:min i y≤j-7
  · rw [pop0 (fun x e v p=>by have:=(bound x e v).mp p;omega)]
  · rw [Rim.popAdd _ (j:=2*a+min i y) (by omega) (by omega),
      popfull (fun x e v=>(bound x e (by omega)).mpr v),
      pop0 (fun x e v p=>by have:=(bound x (by omega) v).mp p;omega)]
    omega

theorem eraseV (l:7≤i) (r:i<y) (active:i<y-1 ∨ y<a-(2*g-3)-1) :
    ¬goodAt a 8 (Regular.mark a g) P (2*a+i) := by
  intro h
  obtain ⟨lo,o,hg,t⟩:=s.range
  obtain ⟨j,le,ri,k,m⟩:∃ j,14≤j ∧ j≤a-(2*g-3) ∧ j-7≤i ∧ i<j ∧
      (pop P a (a+j))%2=0 ∧ (pop P (2*a+(j-7)) (2*a+j))%2=1 := by
    by_cases b:i<y-1
    · obtain ⟨j,q1,q2,q3,q4,q5⟩:∃ j,14≤j ∧ j<y ∧ j-7≤i ∧ i<j ∧ j%2=0 := by
        by_cases d:i<14
        · exact ⟨14,by omega,by omega,by omega,d,by decide⟩
        by_cases e:i%2=0
        · exact ⟨i+2,by omega,by omega,by omega,by omega,by omega⟩
        exact ⟨i+1,by omega,by omega,by omega,by omega,by omega⟩
      exact ⟨j,q1,by omega,q3,q4,by rw [s.upCount (by omega),ite_eq_left (by omega)];exact q5,
        by rw [s.firstCount q1 q2]⟩
    exact ⟨y+2,by omega,by omega,by omega,by omega,
      by rw [s.upCount (by omega),ite_eq_right (by omega)];omega,
      by rw [s.endCount (by omega) (by omega),bit1 (s.last (by omega))];omega⟩
  have stock : ∀ z,z<a+8→cut a 8 P (2*a+i) z :=
    fun z q=>⟨s.full _ (by omega),by unfold D;omega⟩
  apply (recursion.mp h.2).2
  refine ⟨j,(Regular.counts lo o hg stock le (by omega)).mpr ⟨?_,?_⟩⟩
  · rw [Rim.cPop (by omega) (by omega)]
    omega
  have :=Rim.dPop (a:=a) (c:=8) (by omega)
    (by omega:2*a+(j-7)≤2*a+i) (by omega:2*a+i<2*a+j) h.1
  omega
end Shape
#print axioms Shape.eraseU
#print axioms Shape.eraseV

end
end Interval.Eight.Sunset

