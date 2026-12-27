import ArchSpanLast
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Last.loss (s : Data a c k n) (h : Last a c k i P) :
    Loss a c off P := by
  have :=s.ranges;have :=h.wk.low;have :=h.wk.high
  have q:w a k P=1:=popSingle (by omega) (by omega) h.wk.on
    fun z l d p=>by have :=h.unique z l p;omega
  have t:=h.top
  have z:¬P (hi a+a):=by intro p;have :=h.unique _ (by omega) p;omega
  apply Interval.recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,g⟩
  have p:=g.1
  by_cases l:x<lo a k
  · exact quiet s h.toRoom (fun ⟨_,e⟩=>e.elim (fun f=>by omega) (fun f=>t f.1)) l g
  by_cases d:x≤hi a
  · have u:x≠hi a:=fun d=>t (d ▸ p)
    by_cases e:i<x
    · obtain ⟨y,b,c,q⟩:=popPoint (Nat.ne_of_gt h.spare)
      exact (h.reverse s e (by omega) p b c q).reject g
    by_cases b:v a k P%2=1
    · exact (h.trade s (.inl ⟨by omega,by omega,b⟩) p).reject g
    obtain ⟨_,f,_,r⟩:=takeV s.toSize (by omega) d p
    rw [ite_eq_right u] at r
    exact spoil s h.toRoom (by omega) ⟨f,.inl ⟨fun p=>t p.1,by omega,
      by rw [h.wk.clear s.toSize (by omega) (by omega) p]⟩⟩ g
  by_cases b:x<lo a k+a
  · obtain ⟨y,u,d,q,_⟩:=h.wk.next s.toSize h.toReady h.tag
    exact ((h.reverse s u d q (by omega) b p).flip (by unfold D;omega)).reject g
  rcases h.unique x (by omega) p with rfl|e
  · by_cases y:v a k P%2=0
    · exact (h.trade s (.inr ⟨rfl,y⟩) p).reject g
    obtain ⟨_,q₀,_,_,q₁⟩:=highStroke s (by omega) (by omega) p
    exact spoil s h.toRoom (by omega) ⟨fun p=>z p.1,.inl ⟨fun p=>t p.1,by omega,by omega⟩⟩ g
  rw [show x=lo a k+2*a-1 by omega] at g
  by_cases y:v a k P%2=0
  · exact ((h.trade s (.inr ⟨rfl,y⟩) h.wk.on).flip (by unfold D;omega)).reject g
  have f:=prior s.toSize h.toReady h.wk.on (Nat.le_refl _) h.wk.low (by omega)
  exact ((h.trade s (.inl ⟨Nat.le_refl _,h.wk.low,by omega⟩) f).flip (by unfold D;omega)).reject g
#print axioms Last.loss
end Span
end
end Current.Wide.Arch

