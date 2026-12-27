import FanFifthBBoard
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

def stop (k m j : Nat) := j=1 ∨ (5≤j ∧ j<m ∧ j%2=1) ∨ j=m ∨ j=k+3
structure Band (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  top : ∀ z,P z → z<4*a+(k+3)
  slots : ∀ j,stop k m j → pop P (4*a+1) (4*a+j)%2=0

theorem firstAt {B : Nat → Prop} {z : Nat} (v : x≤z) (p:B z) :
    ∃ t,x≤t ∧ t≤z ∧ B t ∧ ∀ j,x≤j → j<t → ¬B j := by
  obtain ⟨L,l,u,r,d⟩:=lastWith (B:=fun t=>B (z-t)) (x:=0) (m:=z-x) (by omega) (by simpa)
  refine ⟨z-L,by omega,by omega,r,?_⟩
  intro j l u e
  exact d (z-j) (by omega) (by omega) (by simpa [show z-(z-j)=j by omega])

theorem Band.mate (s : Bounds a c k m) (g : Band a c k m P) (l : 4*a<x) (p : P x) :
    ∃ y,cut a c P x y ∧ Band a c k m (duo a c P x y) ∧
      (∀ z,z≤4*a → (duo a c P x y z ↔ P z)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=g.top _ p
  obtain ⟨i,il,iu,ip,upper⟩:=lastWith (B:=stop k m) (by omega : 1≤x-4*a) (.inl rfl)
  obtain ⟨j,jl,ju,jp,lower⟩:=firstAt (B:=stop k m) (by omega : x-4*a+1≤k+3) (.inr (.inr (.inr rfl)))
  have d:=g.slots i ip
  have e:=g.slots j jp
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega)] at e
  obtain ⟨y,ly,uy,py,ne⟩:=popOther (by omega : 4*a+i≤x) (by omega : x<4*a+j) p (by omega)
  refine ⟨y,⟨py,by unfold D;omega⟩,⟨holdDuo s g.f (by omega) (by omega),
    fun z q=>g.top z q.1.1,?_⟩,fun z u=>by rw [duo_eq];exact and_iff_left (by unfold Gone D;omega)⟩
  intro t h
  have b:=g.slots _ h
  by_cases k' : t≤i
  · rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];exact and_iff_left (by unfold Gone D;omega))]
    exact b
  have r : j≤t := by
    apply Nat.le_of_not_gt;intro e
    by_cases b:t≤x-4*a
    · exact upper _ (by omega) b h
    exact lower _ (by omega) e h
  have : t≤k+3 := by unfold stop at h;omega
  have :=dropTwo (a:=a) (c:=c) p py (by omega) (by omega : 4*a+1≤x)
    (by omega : x<4*a+t) (by omega) (by omega) (by omega) (by omega)
  omega

end Ends
end
end Screen.DuoPass.FanFifth
