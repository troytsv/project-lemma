import EightHeadChainJoin
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem solve (lo:31≤a) (_o:a%2=1) (mode:g=3∨g=4)
    (front:Front a 8 allPts 0 P) (full:∀ i,i<6→P i) (cap:∀ x,P x→x<2*a-7)
    (v:View a P m) (first:First a P t) :
    Loss a 8 (Regular.mark a g) P ↔ answer g (west a g P) (east a g P) (stock a P) (t-a) m :=
  rowRead ⟨lo,mode,front,full,cap,v⟩ first

theorem major (lo:31≤a) (mode:g=3∨g=4)
    (front:Front a 8 allPts 0 P) (full:∀ i,i<6→P i) (cap:∀ x,P x→x<2*a-7)
    (v:View a P m) (first:First a P t) (many:4≤west a g P) :
    Loss a 8 (Regular.mark a g) P ↔
      (stable g (pop P 6 (a-7)%2) (stock a P%2) ((t-a)%2)).testBit (m/64) := by
  have s:Row a g P m:=⟨lo,mode,front,full,cap,v⟩
  rw [rowRead s first,answer_large many,
    show pop P 6 (a-7)=west a g P+east a g P from Rim.popAdd P (by have:=limits s;omega) (limits s).2]

#print axioms solve
#print axioms major
end
end Interval.Eight.Chain
