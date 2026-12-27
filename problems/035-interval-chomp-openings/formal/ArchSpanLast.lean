import ArchSpanSlide
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

/-- A surviving final Y and a single low Y. -/
structure Last (a c k i : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  top : ¬P (hi a)
  up : mid a k P%2=0
  spare : 0<mid a k P
  tag : v a k P%2=i%2
  wk : First a k P i
  unique : ∀ y, lo a k+a≤y → P y → y=i+a ∨ y+1=lo a k+2*a
  tip : P (lo a k+2*a-1)

theorem Last.reverse (s : Data a c k n) (h : Last a c k i P)
    (l : i<x) (d : x<hi a) (p : P x) (e : hi a<y) (t : y<lo a k+a) (q : P y) :
    Answer a c P x y := by
  have :=s.ranges;have :=h.wk.low;have :=h.wk.high
  have q₀:cut a c P x y:=⟨q,by unfold D;omega⟩
  refine ⟨p,q₀,?_⟩
  have bd:Bare a c k (duo a c P x y):=by
    refine ⟨shared2 s h.toRoom (by omega) (by omega),?_⟩
    intro z pp;by_cases b:z<hi a+a
    · exact b
    have :=h.unique _ (by omega) pp.1.1
    have :=pp.2;unfold D at this;omega
  have m:=(lowerStroke s (by omega) (by omega) p).2
  have v₀:=(takeV s.toSize (by omega : lo a k≤x) (by omega) p).2.2.2
  rw [ite_eq_right (Nat.ne_of_lt d)] at v₀
  obtain ⟨_,m₁,_,m₂,_⟩:=pass s e t q₀
  have f:First a k (duo a c P x y) i:=
    ⟨h.wk.low,h.wk.high,⟨(h.wk.remains s.toSize l (by omega) p).on,by unfold D;omega⟩,
      fun j u d q=>h.wk.left j u d q.1.1⟩
  have g:w a k (duo a c P x y)=1:=
    popSingle (by omega) (by omega) f.on (fun z u d p=>by have :=h.unique _ u p.1.1;omega)
  have :=h.up;have :=h.tag
  refine (law s bd).mpr (.inr ⟨?_,.inr ⟨fun p=>h.top p.1.1,by omega,i,f,?_⟩⟩) <;> unfold duo <;> omega

theorem Last.trade (s : Data a c k n) (h : Last a c k i P)
    (o : (lo a k≤x ∧ x≤i ∧ v a k P%2=1) ∨ (x=i+a ∧ v a k P%2=0))
    (p : P x) : Answer a c P x (lo a k+2*a-1) := by
  have :=s.ranges;have :=h.wk.low;have :=h.wk.high
  have t:cut a c P x (lo a k+2*a-1):=⟨h.tip,by unfold D;omega⟩
  refine ⟨p,t,?_⟩
  have bd:Bare a c k (duo a c P x (lo a k+2*a-1)):=by
    refine ⟨shared2 s h.toRoom (by omega) (by omega),?_⟩
    intro z pp;by_cases b:z<hi a+a
    · exact b
    have :=h.unique _ (by omega) pp.1.1
    have :=pp.2;unfold D at this;omega
  have w₁:w a k (cut a c P x)=0:=by
    apply pop0;intro j l d p
    have :=h.unique j l p.1;have :=p.2;unfold D at this;omega
  obtain ⟨_,_,q,r,b⟩:=past (P:=cut a c P x) s (by omega : hi a+a≤lo a k+2*a-1)
  rw [show duo a c P x (lo a k+2*a-1)=cut a c (cut a c P x) (lo a k+2*a-1) from rfl] at bd ⊢
  have :=h.up;have e:left a k P=v a k P:=by rw [left,bit0 h.top,Nat.add_zero]
  apply (law s bd).mpr;left
  rcases o with ⟨l,d,_⟩|⟨l,_⟩
  · obtain ⟨_,_⟩:=lowerStroke s l (by omega) p
    have :=lowerStroke s l (by omega) p;omega
  have :=highStroke s (by omega) (by omega) p;omega
#print axioms Last.trade
end Span
end
end Current.Wide.Arch

