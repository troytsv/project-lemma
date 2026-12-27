import ArchSpanWingY
import ArchSpanWingLow
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Wing.onX (s : Data a c k n) (h : Wing a c k n P) (l : lo a k≤x)
    (d : x<lo a k+a) (p : P x) (ih : Again a c (Wing a c k n) P) :
    ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨y,b,e,q,f⟩:=h.wash s l d
  obtain ⟨f₀,f₁,f₂,f₃,f₄⟩:=pass s b e q
  rw [show cut a c (cut a c P x) y=duo a c P x y from rfl] at f₀ f₁ f₂ f₃ f₄
  have l₀:=h.lc;have u₀:=h.uc
  obtain ⟨t,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,j,_⟩:=h.band
  have w₀:=bandCount h₁ h₂ h₃ j
  by_cases v:hi a<x
  · obtain ⟨_,_,v₁,v₂,v₃⟩:=pass s v d p
    exact retaliate q ((law s f).mpr (.inl ⟨by omega,by omega,by omega⟩))
  obtain ⟨g₁,g₂⟩:=lowerStroke s l (by omega) p
  obtain ⟨r₁,r₂,q₁,_⟩:=takeV s.toSize l (by omega) p
  by_cases w₁:w a k (cut a c P x)%2=0
  · by_cases r:cut a c P x (hi a)
    · rw [left,bit1 r] at g₁
      exact retaliate q ((law s f).mpr
        (.inr ⟨by omega,.inl ⟨f₀.mpr r,by omega,by omega⟩⟩))
    rw [left,bit0 r] at g₁
    exact spoil s h.toRoom l ⟨r₂,.inl ⟨r,by omega,w₁⟩⟩
  by_cases r:P (hi a)
  · exact h.outside s l (by omega) p r (by omega) ih
  apply retaliate q
  have t₁:=h₇ (Nat.le_antisymm h₃ (Nat.le_of_not_gt (mt h₆.mpr r)))
  have p₁:x≠hi a:=fun e=>r (e ▸ p)
  have r₃:¬cut a c P x (hi a):=fun u=>r u.1
  rw [left,bit0 r₃] at g₁
  have first:First a k (cut a c P x) (lo a k):=by
    have z₁:z=hi a:=by exact Nat.le_antisymm h₃ (Nat.le_of_not_gt (mt h₆.mpr r))
    subst z
    have m:lo a k<x:=by
      apply Nat.lt_of_not_ge;intro h
      have eq:w a k (cut a c P x)=0:=by
        apply pop0;intro i l d p
        have q:=q₁ (i-a) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at q;have :=q.mp p;omega
      omega
    exact ⟨Nat.le_refl _,by omega,(q₁ _ (Nat.le_refl _) (by omega)).mpr
      ⟨(j _ (Nat.le_refl _) (by omega)).mpr (by omega),m⟩,fun _ g f=>by omega⟩
  exact (law s f).mpr (.inr ⟨by omega,.inr ⟨fun u=>r₃ u.1,by omega,
    lo a k,⟨first.low,first.high,⟨first.on,by unfold D;omega⟩,fun _ l d=>by omega⟩,by omega⟩⟩)

theorem Wing.loss (s : Data a c k n) (h : Wing a c k n P) : Loss a c off P := by
  have :=s.ranges
  refine Span.defend (F:=Wing a c k n) (b:=hi a+2*a) ?_ ?_ h
  · intro Q f x p
    by_cases l:x<hi a+a
    · omega
    exact (f.bound s (by omega) p).2
  intro Q f ih x p
  by_cases l:x<lo a k
  · exact quiet s f.toRoom f.bottom.quiet l
  by_cases v:x<lo a k+a
  · exact f.onX s (by omega) v p ih
  by_cases d:x<hi a+a
  · exact f.onY s (by omega) d p ih
  exact f.paired s (by omega) p ih
#print axioms Wing.loss
end Span
end
end Current.Wide.Arch

