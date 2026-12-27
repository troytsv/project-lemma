import TinyEightLowLateBlock
import EightHeadFrost
import EightQuietRear
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

namespace Scene
variable (s:Scene a g b y P z)
include s
theorem early (r:j<14) :
    goodAt a 8 (Regular.mark a g) P j ↔ firstT g (z%8192) j := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  have full:=fun x (l:x<a+14)=>s.toShape.full x (by omega)
  have mid:∀ i,7≤i→i<14→P (2*a+i):=fun i l u=>s.middle _ l (by omega)
  rw [goodAt,and_iff_right (s.toShape.full _ (by omega)),firstT]
  split
  · next l =>
      rw [Frost.fore lo full o hg l,Frost.fire]
      by_cases w:j<2
      · simp [Frost.mask,show j≠2 by omega,show j≠4 by omega]
      rw [show 2*a-7+j=2*a-5+(j-2) by omega,s.chunk (by omega)]
  have e:Loss a 8 (Regular.mark a g) (cut a 8 P j) ↔ rear a P j:=by
    rcases hg with rfl|rfl
    · exact Head.beforePass lo o full s.front mid j (by omega) r
    exact Next.beforePass lo o full s.front mid j (by omega) r
  rw [e,rear,show 2*a-1=2*a-5+4 by omega,s.chunk (by omega)]

theorem regular :
    (∃ j,14≤j ∧ j≤a-g ∧ goodAt a 8 (Regular.mark a g) P j) ↔ rush g b (z%8192) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  rw [rush,decide_eq_true_eq,s.bit12,show 8192=2^13 by decide,Nat.testBit_mod_two_pow,
    decide_eq_true (by decide:0<13),Bool.true_and,s.read _ (by decide),point,ite_eq_left (by decide),
    Nat.add_zero]
  constructor
  · rintro ⟨j,l,u,r⟩
    obtain ⟨a,_,v,w,k⟩:=(s.toShape.over l u).mp r
    exact ⟨a,v,w,k⟩
  rintro ⟨e,q,d,m⟩
  exact ⟨a-4,by omega,by omega,(s.toShape.over (by omega) (by omega)).mpr ⟨e,rfl,q,d,m⟩⟩
end Scene

def lights (g i:Nat) := (Rock.early g).testBit (524287-2^i)
theorem fixedLights : ∀ k:Fin 2, ∀ i:Fin 13, (13-(3+k.val)<i.val ∧ i.val<12) → lights (3+k.val) i.val := by decide +kernel

namespace Shape
variable (s:Shape a g b y P)
include s

theorem glow (w:Cube.View a Q m) (full:Q 8) :
    Regular.mark a g Q ↔ (Rock.early g).testBit m := by
  obtain ⟨lo,o,hg,t⟩:=s.range
  have v:=popDrop (Q:=fun i=>Q i ∧ i≠8) (show 6≤8 by decide) (by omega:8<a-16) full (fun _ _ _=>Iff.rfl)
  rcases hg with rfl|rfl
  · have :=monoPop (l:=6) Q (show a-16≤a-15 by omega)
    rw [Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok lo w,Rock.early,ite_eq_left rfl]
    simp [west,show pop Q 6 (a-15)≠0 by omega]
  rw [Regular.mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read w,Rock.early,
    ite_eq_right (by decide)]
  simp [show pop Q 6 (a-16)≠0 by omega]

theorem bright : Cube.View a P 524287 := by
  obtain ⟨lo,o,hg,t⟩:=s.range
  refine ⟨by decide,fun j l=>?_⟩
  rw [show 524287=2^19-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact iff_of_true l (s.full _ (by unfold cell;split <;>omega))

theorem dark : ¬ Regular.mark a g P := by
  obtain ⟨lo,o,hg,t⟩:=s.range
  rw [s.glow s.bright (s.full _ (by omega))]
  have v:∀ i:Fin 2,¬(Rock.early (3+i.val)).testBit 524287 := by decide +kernel
  simpa only [show 3+(g-3)=g by omega] using v ⟨g-3,by omega⟩

theorem ends (l:a-g<j) (r:j<a-1) : ¬goodAt a 8 (Regular.mark a g) P j := by
  obtain ⟨lo,o,hg,t⟩:=s.range
  let i:=j-(a-13)
  have k:13-g<i ∧ i<12:=by unfold i;omega
  have p:=s.bright
  have m:=p.hit lo (by omega:i<19) (by rw [show 524287=2^19-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];omega)
  rw [Cube.child,ite_eq_right (by omega),cell,ite_eq_right (by omega),show a-13+i=j by unfold i;omega] at m
  have v:=fixedLights ⟨g-3,by omega⟩ ⟨i,by omega⟩
  simp only [show 3+(g-3)=g by omega] at v
  intro e
  exact (recursion.mp e.2).1 ((s.glow m ⟨s.full _ (by omega),by unfold D;omega⟩).mpr (v k))
end Shape

end
end Interval.Eight.Sunset

