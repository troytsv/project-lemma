import ArchSpanMiddle
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem skew (s : Data a c k n) (h : Floor a c k P)
    (p : P (hi a)) (u : mid a k P%2=1) (m : v a k P%2=0)
    (b : ∀ y, P y → y<endY a k) (w₁ : w a k P%2=1)
    (t : First a k P i) (r : i%2≠0) :
    goodAt a c off P (hi a) := by
  have :=s.ranges
  have bd:Bare a c k (cut a c P (hi a)):=by
    refine ⟨floorStep s h (by omega),?_⟩
    intro i p;have :=b i p.1;unfold endY at this;have :=p.2;unfold D at this;omega
  have v₀:=(takeV s.toSize (by omega : lo a k≤hi a) (Nat.le_refl _) p).2.2.2
  rw [ite_eq_left rfl] at v₀
  have :=(lowerStroke s (by omega) (Nat.le_refl _) p).2
  exact ⟨p,(law s bd).mpr (.inr ⟨by omega,.inr ⟨fun q=>q.2 (.inl rfl),
    by rw [topV s.toSize p];exact w₁,i,t.remains s.toSize t.high (Nat.le_refl _) p,by omega⟩⟩)⟩

theorem keeper (s : Data a c k n) (g : First a k Q i) (d : short a k Q ∨ i%2=0) :
    ∃ y,lo a k+a≤y ∧ y<hi a+a ∧ Q y ∧ (¬short a k (cut a c Q y) → aligned a k (cut a c Q y)) := by
  have :=s.ranges;have :=g.low;have :=g.high
  by_cases u:∃ y,lo a k+a≤y ∧ y<hi a+a ∧ Q y ∧ y≠i+a
  · obtain ⟨y,l,r,p,z⟩:=u
    refine ⟨_,l,r,p,?_⟩
    intro q j t
    have h:First a k (cut a c Q y) i:=⟨g.low,g.high,⟨g.on,by unfold D;omega⟩,
      fun _ l r w=>g.left _ l r w.1⟩
    rw [t.unique h]
    exact d.resolve_left fun p=>q fun _ t=>p _ t.1
  refine ⟨_,by omega,by omega,g.on,?_⟩
  intro _ j t
  have :=t.low;have :=t.high
  exact False.elim (u ⟨_,by omega,by omega,t.on.1,fun e=>t.on.2 (.inl e.symm)⟩)

theorem Opened.lowerY (s : Data a c k n) (h : Opened a c k P)
    (l : lo a k+a≤x) (p : P x) (w₁ : w a k (cut a c P x)%2=1)
    (ih : Again a c (Opened a c k) P) : ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨i,g⟩:=pickW w₁
  by_cases b:short a k (cut a c P x) ∨ i%2=0
  · obtain ⟨y,r,t,q,f⟩:=keeper s g b
    have z:=yCount s l (h.bound _ p) p
    have e:= (yCount s r (h.bound _ q.1) q).1 t
    have :=h.matchY
    have f₀:high a k (cut a c P x)%2=0:=by
      by_cases d:x<hi a+a
      · have :=z.1 d;omega
      have :=z.2 (by omega);omega
    apply retaliate q;apply ih _ _ p
    exact h.toPlain.yPair s l r f (by unfold duo;omega) (by unfold duo;omega)
  obtain ⟨u,_,v₁⟩:=h.toPlain.even s
  have j:v a k (cut a c P x)=v a k P:=popEq fun _ l r=>and_iff_left (by unfold D;omega)
  have w:mid a k (cut a c P x)=mid a k P:=popEq fun _ l r=>and_iff_left (by unfold D;omega)
  have :=h.odd
  have y:=skew s (floorStep s h.toRoom (by omega : lo a k≤x))
    ⟨v₁,by unfold D;omega⟩ (by omega) (by omega) (fun _ t=>h.bound _ t.1)
    w₁ g (fun z=>b (.inr z))
  exact retaliate y.1 y.2
#print axioms Opened.lowerY
end Span
end
end Current.Wide.Arch

