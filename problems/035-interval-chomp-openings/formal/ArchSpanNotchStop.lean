import ArchSpanNotch
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Notch.start (s : Data a c k n) (h : Notch a c k P)
    (l : lo a k≤x) (d : x<lo a k+a) (p : P x) :
    ¬goodAt a c off P x := by
  have :=s.ranges
  by_cases n₁:x=lo a k+1
  · exact (h.join (i:=lo a k) s (.inl ⟨n₁,rfl⟩)).reject
  obtain ⟨y,b,e,u⟩:∃ y,hi a+n≤y ∧ y≤hi a+n+1 ∧ x≠y:=by
    by_cases f:x=hi a+n
    · exact ⟨hi a+n+1,by omega,by omega,by omega⟩
    exact ⟨hi a+n,by omega,by omega,f⟩
  have q:cut a c P x y:=⟨(h.allX _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  have bd:Bare a c k (duo a c P x y):=by
    refine ⟨shared2 s h.toRoom l (by omega),?_⟩
    intro j p;by_cases r:j<hi a+a
    · exact r
    have :=(h.allY _ (by omega)).mp p.1.1
    have :=p.2;unfold D at this;omega
  obtain ⟨t₁,v₀,m₁,w₀,t⟩:=h.stats s
  have w₁:w a k (cut a c P x)%2=0:=by
    by_cases r:x=lo a k
    · subst x;unfold w;rw [pop0 (fun i l d g=>g.2 (by unfold D;omega))]
    have eq:w a k (cut a c P x)=w a k P:=by
      apply popEq;intro i u v;apply and_iff_left_of_imp
      intro pp;have :=(h.allY _ u).mp pp;unfold D;omega
    omega
  obtain ⟨f₀,f₁,f₂,f₃,f₄⟩:=pass s (by omega) (by omega) q
  rw [show cut a c (cut a c P x) y=duo a c P x y from rfl] at f₀ f₁ f₂ f₃ f₄
  by_cases r:hi a<x
  · obtain ⟨_,_,v₁,v₂,_⟩:=pass s r d p
    exact retaliate q ((law s bd).mpr (.inl ⟨by omega,by omega,by omega⟩))
  obtain ⟨g₁,g₂⟩:=lowerStroke s l (by omega) p
  by_cases m:cut a c P x (hi a)
  · rw [left,bit1 m] at g₁
    exact retaliate q ((law s bd).mpr (.inr ⟨by omega,.inl ⟨f₀.mpr m,by omega,by omega⟩⟩))
  rw [left,bit0 m] at g₁
  exact spoil s h.toRoom l ⟨(takeV s.toSize l (by omega) p).2.1,.inl ⟨m,by omega,w₁⟩⟩
#print axioms Notch.start
end Span
end
end Current.Wide.Arch

