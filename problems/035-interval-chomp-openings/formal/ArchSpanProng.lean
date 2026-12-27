import ArchSpanPoint
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Prong.flat (s : Data a c k n) (h : Prong a c k i P)
    (l : lo a k≤x) (d : x<hi a) (p : P x) (t : w a k (cut a c P x)%2=0) :
    Answer a c P x (point a k) := by
  have :=s.ranges
  have z:x≠hi a-1:=fun e=>h.gap (e ▸ p)
  have q:cut a c P x (point a k):=⟨h.atTip,by unfold D point;omega⟩
  have bd:Bare a c k (cut a c (cut a c P x) (point a k)):=by
    refine ⟨shared2 s h.toRoom l (by unfold point;omega),?_⟩
    intro z pp;apply Nat.lt_of_not_ge;intro b
    exact pp.2 (.inl (h.only _ b pp.1.1).symm)
  obtain ⟨r,_,_,v₁⟩:=takeV s.toSize l (by omega) p
  rw [ite_eq_right (Nat.ne_of_lt d)] at v₁
  obtain ⟨v₀,v₂,_,u,y⟩:=past (P:=cut a c P x) s (by unfold point;omega : hi a+a≤point a k)
  have :=h.tag;have :=h.trunk;have :=(lowerStroke s l (by omega) p).2
  exact ⟨p,q,(law s bd).mpr (.inr ⟨by omega,
    .inl ⟨v₀.mpr (r.mpr ⟨h.high,by omega⟩),by omega,by omega⟩⟩)⟩

theorem Prong.loss (s : Data a c k n) (h : Prong a c k i P) : Loss a c off P := by
  have :=s.ranges;have :=h.first.low;have :=h.first.high
  have :=h.index;have :=h.tag
  have no:¬key a k P:=by
    rintro ⟨_,(⟨u,_⟩|⟨_,_,j,t,p⟩)⟩
    · exact u h.high
    have :=t.unique h.first;omega
  apply Interval.recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,g⟩
  have p:=g.1
  by_cases l:x<lo a k
  · exact quiet s h.toRoom no l g
  by_cases d:x<hi a
  · by_cases u:w a k (cut a c P x)%2=0
    · exact (h.flat s (by omega) d p u).reject g
    have r:i<x:=by
      apply Nat.lt_of_not_ge;intro b
      have :=h.first.clear s.toSize (by omega) b p;omega
    obtain ⟨f,b,_,v₁⟩:=takeV s.toSize (by omega : lo a k≤x) (by omega) p
    rw [ite_eq_right (Nat.ne_of_lt d)] at v₁
    exact spoil s h.toRoom (by omega) ⟨b,.inr ⟨f.mpr ⟨h.high,by omega⟩,by omega,
      i,h.first.remains s.toSize r (by omega) p,by omega⟩⟩ g
  by_cases e:x=hi a
  · subst x;exact h.endCut s g
  by_cases b:x<lo a k+a
  · exact (h.onU s (by omega) b p (by omega) (by omega) h.first.on).reject g
  by_cases v:x<hi a+a
  · have f:=h.trunk;unfold mid at f
    obtain ⟨y,r,d,u⟩:=popPoint (P:=P) (l:=hi a+1) (r:=lo a k+a) (by omega)
    exact ((h.onU s r d u (by omega) v p).flip (by unfold D;omega)).reject g
  have f:=prior s.toSize h.toReady h.first.on (Nat.le_refl _) h.first.low (by omega)
  have q:=h.flat s (Nat.le_refl _) (by omega) f
    (by rw [h.first.clear s.toSize (Nat.le_refl _) h.first.low f])
  rw [h.only _ (by omega) p] at g
  exact (q.flip (by unfold D point;omega)).reject g
#print axioms Prong.loss
end Span
end
end Current.Wide.Arch

