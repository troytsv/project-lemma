import WBayJoin
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

theorem bay (s : Size a p n g) (b : 2*a+p≤u+3) (z : u+2≤2*a+p) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) (both a p u) := by
  have := s.pe;have := s.low
  have hp : 4+2*((p-4)/2)=p := by omega
  obtain ⟨w,wire,tracks,bounds,printed,yes⟩ := certificate s b z hp
  have lay := layout (u:=u) s
  have shape := canvas s lay printed
  have q := collect s shape wire start bounds entryZ
  have d : ∀ Q, Whole a p n g Q → (accepts w 2 Q ↔ marked a p Q) := by
    intro Q keep
    exact (Lens.entry (tracks Q) ready shape.order (shape.down keep)).trans (predict s keep hp)
  apply (q.correct (covered s b z) d).mp
  apply yes
  intro i e
  obtain ⟨_,f,_⟩ := lay.entry e
  exact f.matching s b z

theorem late (s : EvenCut.Size a p) (x : Nat) (l : 2*a+p-7≤x) (h : x≤2*a+p-6) :
    EvenCut.afterTwo a p x (2*a-p-1) := by
  have := s.offset;have := s.wide;have := s.aEven;have := s.cEven
  let k := p-4
  let n := a-3*k-4
  have e : Size a k n (n+k+1) := by
    unfold n k;constructor <;> omega
  have r := bay e (u:=x) (by unfold k;omega) (by unfold k;omega)
  unfold both at r
  rw [show k+4=p by unfold k;omega,show 2*a-k-5=2*a-p-1 by unfold k;omega] at r
  exact r
#print axioms bay
#print axioms late
end
end Current.Wide.Bay

