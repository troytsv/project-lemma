import FanFifthEStandard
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
namespace Mount
variable (s : Bounds a c k m) (h : Mount a c m i P)
include s h
theorem lateCase (b : Late a c k m) (j : i=m-1) (t : ∀ z,duo a c P (4*a+3) (5*a-m+2) z → z<6*a) :
    Loss a c off (duo a c P (4*a+3) (5*a-m+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine b (after s h.f (by omega) (by omega)) ?_
  intro z l;by_cases u:z<6*a
  · unfold duo cut D;rw [h.pts _ l u];omega
  exact iff_of_false (fun p=>u (t _ p)) (by omega)

theorem earlyCase (b : Early a c m) (j : i=m-2) (l : 4*a+3≤x) (u : x<4*a+i)
    (t : ∀ z,duo a c P x (5*a-1) z → z<6*a) :
    Loss a c off (duo a c P x (5*a-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine b (t:=x-4*a) (by omega) (by omega) (after s h.f (by omega) (by omega)) ?_
  intro z l;by_cases u:z<6*a
  · unfold duo cut D;rw [h.pts _ l u];omega
  exact iff_of_false (fun p=>u (t _ p)) (by omega)

theorem play (sh : Shear a c k m) (b : Late a c k m) (e : Early a c m)
    (p : i=m-1 → P (6*a+1)) (x : Nat) (l:4*a<x) (u:x<6*a) (v:P x)
    (t : ∀ z,duo a c P x (endMove a m i x) z → z<6*a) :
    Loss a c off (duo a c P x (endMove a m i x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.e;have :=(h.pts x l u).mp v
  unfold endMove at *
  split at t
  next d =>
    subst x;simp only [ite_true];exact h.twin s t
  next d =>
    rw [ite_eq_right d]
    split at t
    next w =>
      rw [ite_eq_left w];obtain ⟨rfl,q⟩:=w;exact h.lateCase s b q t
    next w =>
      rw [ite_eq_right w]
      split at t
      next y =>
        rw [ite_eq_left y]
        by_cases n:i=m-2
        · rw [ite_eq_left n] at t ⊢;exact h.earlyCase s e n (by omega) y t
        rw [ite_eq_right n] at t
        have :=t (6*a+1) ⟨⟨p (by omega),by unfold D;omega⟩,by unfold D;omega⟩
        omega
      next y =>
        rw [ite_eq_right y]
        by_cases z:x=5*a-m+2
        · rw [ite_eq_left z,show x=4*a+k+3 by omega]
          exact (h.stem s sh 3 (by omega) (by omega)).mpr rfl
        rw [ite_eq_right z] at t ⊢
        by_cases g:x=5*a-1 ∧ i=m-2
        · rw [ite_eq_left g,Interval.swapped] at t ⊢
          obtain ⟨rfl,g⟩:=g;exact h.earlyCase s e g (by omega) (by omega) t
        rw [ite_eq_right g] at t ⊢
        by_cases r:x<5*a
        · rw [ite_eq_left r];exact h.usual s sh (by omega) r (by omega) (by omega)
        rw [ite_eq_right r] at t ⊢
        by_cases a':x=5*a
        · rw [ite_eq_left a',a',Interval.swapped]
          exact h.usual s sh (by omega) (by omega) (by omega) (by omega)
        rw [ite_eq_right a'] at t ⊢
        by_cases w:x=5*a+1
        · rw [ite_eq_left w,w] at t ⊢;exact h.slotOne s t
        rw [ite_eq_right w,ite_eq_left u,show x=6*a+i-m by omega,Interval.swapped]
        exact (h.dwell s).2.2
#print axioms play
end Mount
end Ends
end
end Screen.DuoPass.FanFifth
