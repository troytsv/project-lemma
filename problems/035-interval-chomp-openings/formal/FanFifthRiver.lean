import FanFifthSpring
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

structure River (a k m t d : Nat) (P R : Board) : Prop where
  here : ∀ z, 1≤z → z≤m →
    joint a k R z=⟨ink P (3*a+z) && decide (z<d),decide (z≠d),
      ink P (3*a+(k+z)) && decide (d<z ∧ z<t),decide (z≠t)⟩
  level : meter a k R (m-3)=pop P (3*a+2) (3*a+(m-3)+1)

theorem river (s : Bounds a c k m) (f : Room a c (3*a) P)
    (h0 : P (3*a)) (l : 4≤i) (u : i≤m) (v : m-2≤j) (b : j≤m)
    (w : ∀ n R, 3+2*n+3=m → River a k m i j P R →
      CrestRead.inside (joint a k R) right n (header n (joint a k R) 6)=1) :
    Answer a c P (2*a+(k+i)) (2*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine CrestRead.start s.toSize s.e f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z q;unfold D;omega) ?_
  intro r n e hn
  let R:=Interval.duo a c P (2*a+(k+i)) (2*a+j)
  have gd (z) (h:z<a) : R (2*a+z) ↔ z≠k+i ∧ z≠j := by
    unfold R Interval.duo cut D;simp only [f.haveAt (2*a+z) (by omega) (by omega),true_and];omega
  have gq (z) (h:z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z<k+i ∧ (z<j ∨ k+j<z) := by
    unfold R Interval.duo cut D
    exact ⟨fun v=>⟨v.1.1,by have :=v.1.2;have :=v.2;omega⟩,fun v=>⟨⟨v.1,by have :=v.2;omega⟩,by have :=v.2;omega⟩⟩
  have tp : Profile.tip a R=right := by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    refine ⟨(gd 0 (by omega)).mpr (by omega),(gq 0 (by omega)).mpr ⟨h0,by omega⟩,?_⟩
    intro p;exact p.1.2 (by unfold D;omega)
  have sz : ∀ z, m<z → z≤m+(1+2*r) → Profile.slot a R z=lit := by
    intro z a b
    rw [slotLit,gd _ (by omega),gq _ (by omega)];omega
  change CrestRead.inside (joint a k R) (Profile.tip a R) n
    (header n (joint a k R) (outside m (Profile.slot a R) r 3))=1
  rw [tp,normal r sz]
  apply w n R hn
  constructor
  · intro z l h
    simp only [joint,Joint.mk.injEq,Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,
      Bool.eq_iff_iff.mpr ?_⟩
    all_goals simp only [onB,Bool.and_eq_true,decide_eq_true_eq,gq z (by omega),gd z (by omega),
      gq (k+z) (by omega),gd (k+z) (by omega)] <;> constructor <;> intro hyp <;> first | omega | exact ⟨hyp.1,by have :=hyp.2;omega⟩
  unfold meter
  rw [pop0 (l:=3*a+k+2) (by
    intro z d e q
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
    have :=(gq _ (by omega)).mp q;omega),Nat.add_zero]
  apply popEq
  intro z d e
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
  rw [gq _ (by omega)];exact and_iff_left (by omega)

end
end Screen.DuoPass.FanFifth
