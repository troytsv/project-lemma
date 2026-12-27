import CrestPassFifthTips
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


def GuardZero (a c k m : Nat) : Prop :=
  ∀ P b, Desk a c 0 P → Zig a k m b P → XEven a m P →
    ∀ x, 3*a<x → x<4*a → ¬goodAt a c off P x

theorem play {I : Board → Prop} (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (d : i≤1) (h : Desk a c i P) (t : I P)
    (top : ∀ P, I P → XEven a m P ∨ Flag a k P)
    (q : ∀ P, Desk a c i P → I P → ∀ x, 3*a<x → x<4*a → ¬goodAt a c off P x)
    (turn : ∀ P, Desk a c i P → I P → ∀ x, 4*a+3≤x → P x →
      ∃ y, 4*a+3≤y ∧ P y ∧ x≠y ∧ I (duo a c P x y)) : Loss a c off P := by
  have :=s.sum;have :=s.offset
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    by_cases f : x≤3*a
    · exact CoastPass.initial s e h.f (by omega) f ⟨p,g⟩
    by_cases b : x<4*a
    · exact q _ h t x (by omega) b ⟨p,g⟩
    by_cases y : x<4*a+3
    · have z := (h.small (x-4*a) (by omega)).mp ((show x=4*a+(x-4*a) by omega) ▸ p)
      apply endpoint s e l w h d (top _ t)
      rw [show 4*a+i=x by omega]
      exact ⟨p,g⟩
    obtain ⟨y,j,r,k,g'⟩:=turn _ h t _ (by omega) p
    have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (h.stop _ p)
    exact (Interval.recursion.mp g).2 ⟨_,⟨r,by have :=h.stop _ r;unfold D;omega⟩,
      ih _ (n ▸ dec) (h.pair s p r (by omega) j k) g' rfl⟩

theorem zeroLoss (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (g : GuardZero a c k m) (h : Desk a c 0 P) (z : Zig a k m b P) (t : XEven a m P) :
    Loss a c off P :=
  play (I:=fun P=>Zig a k m b P ∧ XEven a m P) s e l w (by omega) h ⟨z,t⟩
    (fun _ y=>.inl y.2) (fun _ h y=>g _ _ h y.1 y.2)
    (fun _ h y _ u p=>y.1.play s h y.2 p u)

theorem oneLoss (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (g : One a c k) (h : Desk a c 1 P) (f : Flag a k P) :
    Loss a c off P :=
  play s e l w (by omega) h f (fun _ y=>.inr y) g
    (fun _ h y _ u p=>y.pair s h u p)

#print axioms zeroLoss
#print axioms oneLoss

end
end Screen.DuoPass.FifthHigh
