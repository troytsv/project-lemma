import TinyEightLowLateScene
import TinyEightCounts
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

namespace Shape
variable (s:Shape a g b y P)
include s
theorem range :
    31≤a ∧ a%2=1 ∧ (g=3∨g=4) ∧ 2*g-2≤b ∧ b≤10 ∧ b%2=0 ∧ y+b=a ∧
    21≤y ∧ y%2=1 ∧ y<a-(2*g-3) ∧ a-g≤y+7 ∧ (a-(2*g-3))%2=0 := by
  have lo:=s.lo;have e:=s.edge;have o:=s.odd
  obtain ⟨h,l,u,q⟩:=s.cases
  omega

theorem full (x) (l:x<a+21) : P x := by
  have :=s.range; exact (s.floor x (by omega)).mpr (by omega)

theorem gone (i) (l:y≤i) (r:i<a) : ¬P (2*a+i) := by
  intro p
  have :=s.cap _ p
  omega

theorem middlePt (left:2*a+7≤x) (right:x<2*a+(y-1)) : P x := by
  have :=s.middle (x-2*a) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at this

theorem upCount (r:j≤a-(2*g-3)) : pop P a (a+j)=if j≤y then j else j-1 := by
  have :=s.range
  split
  · rw [popfull (by intro x _ d;rw [s.floor _ (by omega)];omega)]
    omega
  have q:=popDrop (P:=fun _=>True) (Q:=P) (by omega:a≤a+y) (by omega:a+y<a+j) trivial
    (by intro x _ v;rw [s.floor _ (by omega),true_and])
  rw [popfull (P:=fun _=>True) (by simp)] at q
  omega

theorem firstCount (l:14≤j) (r:j<y) :
    pop P (2*a+(j-7)) (2*a+j)=7 := by
  rw [popfull (fun x z h=>s.middlePt (by omega) (by omega))]
  omega

theorem endCount (l:y≤j) (r:j≤a-g) :
    pop P (2*a+(j-7)) (2*a+j)=y+6+bit P (2*a+(y-1))-j := by
  have :=s.range
  by_cases e:y+7=j
  · have t:=s.last (by omega)
    rw [pop0 (by intro x h u p;have:=s.cap _ p;omega),bit1 t]
    omega
  rw [Rim.popAdd P (j:=2*a+y) (by omega) (by omega),
    pop0 (P:=P) (l:=2*a+y) (by intro x u v p;have:=s.cap _ p;omega),
    show 2*a+y=2*a+(y-1)+1 by omega,pop,ite_eq_left (by omega),
    popfull (fun x h t=>s.middlePt (by omega) t)]
  omega

theorem over (l:14≤j) (r:j≤a-g) :
    goodAt a 8 (Regular.mark a g) P j ↔
    g=4 ∧ j=a-4 ∧ b=6 ∧ ¬P (2*a+(y-1)) ∧ P (2*a-5) := by
  obtain ⟨lo,o,hg,t⟩:=s.range
  rw [Regular.counts lo o hg (fun x h=>s.full x (by omega)) l r]
  have prev:=s.last
  have tail:=digit P (2*a+(y-1))
  by_cases lt:j<y
  · rw [s.firstCount l lt]
    omega
  rw [s.endCount (by omega) r]
  by_cases e:j≤a-(2*g-3)
  · rw [s.upCount e]
    by_cases ds:y<a-(2*g-3)-1
    · rw [bit1 (prev ds)];split <;>omega
    split <;>omega
  have q:g=4:=by omega
  have x:j=a-5+1:=by omega
  have y0:=s.upCount (j:=a-5) (by omega)
  have f:=digit P (2*a-5)
  rw [x,Nat.add_succ,pop,ite_eq_left (by omega),y0,ite_eq_right (by omega),show a+(a-5)=2*a-5 by omega]
  by_cases ds:y<a-(2*g-3)-1
  · rw [bit1 (prev ds)];omega
  rcases tail with ⟨q1,p1⟩|⟨q1,p1⟩ <;> rcases f with ⟨q2,p2⟩|⟨q2,p2⟩ <;> simp [q1,q2,p1,p2] <;>omega
end Shape

end
end Interval.Eight.Sunset

