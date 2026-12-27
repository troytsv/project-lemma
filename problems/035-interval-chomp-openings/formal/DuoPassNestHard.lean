import DuoPassNestPair
import CrestPassDawnDive
import ZeroPassClose2
import ZeroPassLift
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest

namespace Loom
variable (s:Bounds a c k m) (h:Loom a c k m i P)
include s h


theorem hard (l:i≤j) (u:j<a) (p:P (3*a+j)) (e:ys a k (cut a c P (3*a+j))%2=1)
    (ih : ∀ y,cut a c P (3*a+j) y → Loom a c k m i (duo a c P (3*a+j) y) →
      Loss a c off (duo a c P (3*a+j) y)) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=h.iu;have :=h.il;have :=h.ie
  let R:=cut a c P (3*a+j)
  have live : ∃ t, 4*a+k+1≤t ∧ t<5*a ∧ R t :=
    popPoint (by change ys a k R≠0;change ys a k R%2=1 at e;omega)
  obtain ⟨t,t₁,t₂,t₃⟩:=live
  by_cases two:P (3*a+2)
  case neg =>
    refine Dawn.dive s (evenTop s) (closeBoth s).1 ⟨h.f,h.q0,h.q1,h.tip,?_⟩ h.par
      (h.middle s t₃.1 (by omega) t₂) two (by omega) u
    intro z v w;have :=h.cap _ v
    by_cases b:4*a+2≤z ∧ z<4*a+i
    · exact False.elim (two (Islands.down s h.f v (by omega) (by unfold D;omega)))
    omega
  have two':R (3*a+2):=⟨two,by unfold D;omega⟩
  have three:R (3*a+3):=⟨(h.qp 2 (by omega) (by omega) rfl).mp two,by unfold D;omega⟩
  have d : hs a R%2=0:=by unfold R;rw [Dawn.dual s p (by omega) u];have :=h.par;omega
  have lift : ∀ y, R (3*a+y) → 2≤y → y<a → hs a (cut a c R (3*a+y))%2=1 := by
    intro y q l u;rw [Dawn.dual s q (by omega) u];omega
  have stay (z) (l:4*a+k<z) (u:z<5*a) (v:R z) : 4*a+k+(i+1)<z:=by have :=h.cap _ v.1;omega
  let W:=cut a c R (3*a+2)
  have odd : FifthHigh.Odd a c k W := by
    refine ⟨⟨kept s.toSize h.f (by omega) (by omega),⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.tip,by unfold D;omega⟩,by unfold D;omega⟩,
      ?_⟩,fun v=>v.2 (.inl rfl),lift 2 two' (by omega) (by omega),?_⟩
    · intro z v w;have :=h.cap _ v.1.1;have :=v.2;unfold D at this;omega
    unfold ys;rw [popEq (Q:=R) (by intro z l u;apply and_iff_left_of_imp;intro v;have :=stay z (by omega) u v;unfold D;omega)]
    exact e
  rintro ⟨_,loss⟩
  apply (Interval.recursion.mp loss).2
  by_cases b:R (3*a+(k+m))
  case neg => exact ⟨_,two',odd.loss s (evenTop s) (closeBoth s).1 (fun q=>b q.1)⟩
  by_cases y:R (5*a-1)
  · have w:W (5*a-1):=⟨y,by unfold D;omega⟩
    refine ⟨_,two',Dawn.bright s (evenTop s) (closeBoth s).1 odd ⟨?_,3,⟨by omega,by omega,
      ⟨three,by unfold D;omega⟩,?_⟩,.inl rfl⟩⟩
    · intro z l u;exact Islands.down s odd.f w (by omega) (by unfold D;omega)
    intro z l u;have :z=2:=by omega
    subst z;exact odd.absent
  refine ⟨_,b,ih _ b ?_⟩
  refine ⟨kept s.toSize h.f (by omega) (by omega),h.il,h.iu,h.ie,
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun q=>h.gap q.1.1,⟨⟨h.tip,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ q=>h.cap _ q.1.1,lift _ b (by omega) (by omega),?_,?_,.inr ⟨?_,.inl (fun q=>q.2 (.inl rfl))⟩⟩
  · intro z l u f;rw [duo_eq,duo_eq,h.xp z l u f];exact and_congr_right fun _=>by unfold Gone D;omega
  · intro z l u f;rw [duo_eq,duo_eq,h.qp z l u f];exact and_congr_right fun _=>by unfold Gone D;omega
  unfold ys;rw [popEq (Q:=R) (by
    intro z l u;apply and_iff_left_of_imp;intro v
    have : z≠5*a-1:=fun g=>y (g ▸ v)
    unfold D;omega)]
  exact e
end Loom
#print axioms Loom.hard
end Nest
end
end Screen.DuoPass.Film
