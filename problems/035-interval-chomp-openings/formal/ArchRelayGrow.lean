import ArchRelayTrim
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem joinLong (s : Size a c k n) (o : n%2=1) (e : n<k)
    (f : Foundation a c k n) (v : Support a c k n)
    (h : Long a c k n t P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big
  induction z : pop P (2*a) (3*a) using Nat.strongRecOn generalizing P t with
  | ind m ih =>
    by_cases u : P (4*a+1)
    case neg => exact liftRoof s o f (noOne s h.toWindow u h.even)
    have a₁:=h.lo;have a₂:=h.hi
    have d : P (2*a+2) := by
      have w:=h.even;unfold span at w
      obtain ⟨y,l,_,p,r⟩:=popOther (Nat.le_refl _) (by omega : 4*a+1<4*a+k+1) u w
      exact h.toWindow.d2 s (by omega) p
    apply Play.all id
    intro x p
    have b:=h.bound x p
    by_cases j : x≤2*a+1 ∨ x=3*a
    · exact flat s h.toWindow f p (by omega) (by intro i;omega)
    by_cases w : 4*a≤x
    · exact h.aMove s o f u w p
    by_cases r : 3*a<x
    · exact replyQ s h.toWindow f r (by omega) p
    by_cases g : x=2*a+k+n
    · exact replyN s h.toWindow f g p
    by_cases y : 2*a+k+2≤x
    · have a₀:=middle s o h.toReady (h.toWindow.d0 s) h.q0 h.full y (by omega)
      exact .pick a₀.2.1 a₀.2.2
    by_cases i : 2*a+n+2≤x
    · exact replyD s h.toWindow f (by omega) (by omega) p d (.inr i)
    have l : 2*a+2≤x := by omega
    have r₁ : x<2*a+n+2 := by omega
    let b₀:=min t (x-2*a)
    have i₀ : 2≤b₀ := by unfold b₀;omega
    have j₀ : b₀≤n+1 := by unfold b₀;omega
    have k₀ : 2*a+b₀≤x := by unfold b₀;omega
    by_cases l₀ : b₀%2=1
    · exact .pick (x:=2*a+k+n) ⟨h.full _ (by omega) (by omega),by unfold D;omega⟩
        (v _ (withoutTip s e h l r₁ p l₀))
    have l₁ : b₀%2=0 := by omega
    by_cases l₂ : pop P (4*a+1) (4*a+b₀)%2=1
    · have p₀:=h.fixed _ (Nat.le_refl _) (by omega)
      have t₀:=narrow s e h l r₁ p (by omega : 2*a+b₀≤2*a+n+2)
        (Nat.le_refl _) p₀ (by omega) l₁
      refine .pick (x:=2*a+n+2) ⟨p₀,by unfold D;omega⟩ (liftRoof s o f (noOne s t₀ ?_ ?_))
      · intro g;exact g.2 (by unfold D;omega)
      change span a k (duo a c P x (2*a+n+2))%2=0
      rw [topPair s e h l r₁ (by omega : 2*a+b₀≤2*a+n+2) (Nat.le_refl _),ite_eq_left rfl]
      rw [popFront P (by omega : 4*a+1<4*a+b₀),bit1 u,show 4*a+1+1=4*a+2 by omega] at l₂
      change pop P (4*a+2) (4*a+b₀)%2=0
      omega
    obtain ⟨y₀,y₁,y₂,q,q₁⟩:=h.spare s l r₁ p l₁
    have t₀:=narrow s e h l r₁ p y₁ (Nat.le_of_lt y₂) q q₁ l₁
    have w₀ : Long a c k n b₀ (duo a c P x y₀) := by
      refine ⟨t₀,i₀,j₀,fun y b g=>⟨⟨h.fixed y b g,by unfold D;omega⟩,by unfold D;omega⟩,
        trimmed s e h l r₁ y₁ (.inl (Nat.le_of_lt y₂)),?_⟩
      rw [topPair s e h l r₁ y₁ (Nat.le_of_lt y₂),ite_eq_right (by omega)]
      change pop P (4*a+1) (4*a+b₀)%2=0
      omega
    refine .pick (x:=y₀) ⟨q,by unfold D;omega⟩ (ih _ ?_ w₀ rfl)
    have a₃:=popDrop (Q:=cut a c P x) (by omega : 2*a≤x) (by omega : x<3*a) p (by
      intro i b w;unfold cut D;apply and_congr_right;intro;omega)
    have a₄:=popDrop (Q:=duo a c P x y₀) (by omega : 2*a≤y₀) (by omega : y₀<3*a)
      (P:=cut a c P x) ⟨q,by unfold D;omega⟩ (by
        intro i b w;unfold duo cut D;apply and_congr_right;intro;omega)
    change pop (duo a c P x y₀) (2*a) (3*a)<m
    omega
#print axioms joinLong

end Relay
end
end Current.Wide.Arch

