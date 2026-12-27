import DuoPassYOut
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

open Layers
theorem inner (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (p : P2 a c m)
    (g : FifthHigh.Tests a c r m) : FanFifth.Inner a c m := by
  intro u v e x b d
  have := s.length;have :=s.cm; have :=s.em
  by_cases t : innerMove a m u v x=3*a+m+2
  · exact EdgeFifth.inner s h w u v e x t b d
  by_cases y : 4*a≤x ∧ x<5*a+1
  · exact FifthHigh.inner s h g u v e x y.1 y.2 b d
  have e' := e;unfold joints at e'
  unfold bandMove at b;unfold strand at d

  have n := even (bounds s h w) (Cycle.noY (bounds s h w))
  by_cases z : x=5*a+1
  · have m' : innerMove a m u v x=3*a+2 := by
      unfold innerMove;rw [ite_eq_right (by omega),ite_eq_left z]
    rw [m',z,Layers.swap];exact innerTwo s h w n e
  have m' : 3*a<x ∧ x≤3*a+m := by omega
  have i' : x≠4*a+1 := by omega
  have b' : ¬4*a<x := by omega
  unfold innerMove at t ⊢
  rw [ite_eq_right i',ite_eq_right z,ite_eq_right b'] at t ⊢
  by_cases f : x=3*a+1
  · rw [ite_eq_left f,f,Layers.swap];exact innerOne s h w e (by omega) (by omega) (by omega)
  rw [ite_eq_right f] at t ⊢
  by_cases t' : x=3*a+2
  · rw [ite_eq_left t',t'];exact innerTwo s h w n e
  rw [ite_eq_right t'] at t ⊢
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  rw [Nat.add_sub_cancel_left] at t ⊢
  by_cases j : i%2=0
  · rw [ite_eq_left j] at t ⊢
    have a : ¬3*a+i<3*a+v := fun b => t (ite_eq_left b)
    rw [ite_eq_right a];exact innerOne s h w e (by omega) (by omega) (by omega)
  rw [ite_eq_right j] at t ⊢
  by_cases al : 3*a+i<3*a+v
  · rw [ite_eq_left al];exact innerOne s h w e (by omega) (by omega) (by omega)
  rw [ite_eq_right al] at t ⊢
  have l : 3*a+i≤3*a+u := Nat.le_of_not_gt (fun b=>t (ite_eq_right (by omega)))
  rw [ite_eq_left l];exact strandBack s h w p e (by omega) (by omega) (by omega)

theorem together (s : Params a c r m) (h : 10≤m) (w : 3*m≤r) (p : P2 a c m)
    (l : FinalPoint a c) (g : FifthHigh.Tests a c r m) (left : FanFifth.SideLaw a c (a-c) m)
    (right : FanFifth.EndLaw a c (a-c) m) : Fifth a c m :=
  let f := outer s h w p l g
  let t := inner s h w p g
  ⟨f,FanFifth.exits s h w f t left right,t⟩

#print axioms outer
#print axioms inner
#print axioms together

end
end Screen.DuoPass.Y

