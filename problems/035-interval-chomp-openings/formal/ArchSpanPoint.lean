import ArchSpanOpened
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

def point (a k : Nat) := lo a k+2*a-2

structure Prong (a c k i : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  high : P (hi a)
  gap : ¬P (hi a-1)
  tag : v a k P%2=1
  trunk : mid a k P%2=1
  no : ¬P (lo a k+a-1)
  part : w a k P%2=1
  atTip : P (point a k)
  only : ∀ x, hi a+a≤x → P x → x=point a k
  index : i%2=1
  first : First a k P i

theorem Prong.onU (s : Data a c k n) (h : Prong a c k i P)
    (l : hi a<x) (d : x<lo a k+a) (p : P x)
    (u : lo a k+a≤y) (e : y<hi a+a) (t : P y) :
    Answer a c P x y := by
  have :=s.ranges
  have o:x≠lo a k+a-1:=fun e=>h.no (e ▸ p)
  have q:cut a c P x y:=⟨t,by unfold D;omega⟩
  have bd:Bare a c k (cut a c (cut a c P x) y):=by
    refine ⟨shared2 s h.toRoom (by omega) (by omega),?_⟩
    intro z pp;apply Nat.lt_of_not_ge;intro b
    have j:=h.only _ b pp.1.1;unfold point at j
    exact pp.1.2 (by unfold D;omega)
  obtain ⟨_,_,p₁,p₂,p₃⟩:=pass s l d p
  obtain ⟨_,_,q₁,q₂,q₃⟩:=highStroke s u e q
  have f:left a k P%2=0:=by rw [left,bit1 h.high];have :=h.tag;omega
  have :=h.part;have :=h.trunk
  exact ⟨p,q,(law s bd).mpr (.inl ⟨by omega,by omega,by omega⟩)⟩

theorem Prong.endCut (s : Data a c k n) (h : Prong a c k i P) : ¬goodAt a c off P (hi a) := by
  have :=s.ranges;have :=h.first.high;have :=h.first.low
  have bd:Bare a c k (cut a c P (hi a)):=by
    refine ⟨floorStep s h.toRoom (by omega),?_⟩
    intro z pp;apply Nat.lt_of_not_ge;intro b
    have j:=h.only _ b pp.1;unfold point at j
    exact pp.2 (by unfold D;omega)
  have q:=h.first.remains s.toSize h.first.high (Nat.le_refl _) h.high
  have j:=(takeV s.toSize (by omega : lo a k≤hi a) (Nat.le_refl _) h.high).2.2.2
  rw [ite_eq_left rfl] at j
  have :=h.index;have :=h.tag
  obtain ⟨y,g,l,r,f⟩:=narrow s bd.toReady q (by omega)
  apply retaliate r
  have g₁:=q.remains s.toSize g (by omega) r
  have g₂:=(takeV s.toSize (by omega : lo a k≤y) (by omega) r).2.2.2
  rw [ite_eq_right (Nat.ne_of_lt l)] at g₂
  have :=h.trunk
  have :=(lowerStroke s (by omega) (Nat.le_refl _) h.high).2
  have :=(lowerStroke s (by omega) (by omega) r).2
  have t:Bare a c k (cut a c (cut a c P (hi a)) y):=
    ⟨floorStep s bd.toRoom (by omega),fun _ u=>bd.bound _ u.1⟩
  exact (law s t).mpr (.inr ⟨by omega,.inr ⟨fun p=>p.1.2 (.inl rfl),by omega,_,g₁,by omega⟩⟩)
#print axioms Prong.endCut
end Span
end
end Current.Wide.Arch

