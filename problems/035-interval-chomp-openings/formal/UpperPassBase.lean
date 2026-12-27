import UpperPassSlots
import FanPass
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

structure Base (a c k m : Nat) (P : Board) : Prop where
  s : Frame a c k m
  legal : Legal a c P
  allA : full a c P
  tail : P (a-1)
  allB : ∀ i, i<m+2 → P (a+i)
  allC : ∀ i, i<m+2 → P (2*a+i)

theorem twoLegal (g : Legal a c P) (x y : Nat) : Legal a c (duo a c P x y) :=
  (g.cutAt (x:=x) (by omega)).cutAt (by omega)

theorem absentA (s : Base a c k m P) (x : Nat) (ly : a-1≤y) :
    miss a c x (duo a c P x y) := by
  have := s.s.arith
  intro t ht
  rw [duo_eq,and_iff_right (s.allA t ht)]
  unfold Gone D; omega

theorem misses (s : Frame a c k m) (h : miss a c i P) (li : i<a-c) :
    Fans.ground a c P%2=0 := by
  have e := popDrop (P:=fun _ => True) (Q:=P) (Nat.zero_le i) li trivial
    (fun t _ v => by rw [h _ v,true_and])
  rw [popfull (fun _ _ _ => trivial)] at e
  have := s.arith
  unfold Fans.ground; omega

theorem oneAC (f : Pass a c) (s : Base a c k m P) (lo : m<i) (hi : i<a-c)
    (b : Fans.low a i P%2=1) (d : pop P (2*a+i-m) (2*a+i)%2=1)
    (l : i≤j+m) (r : j<i) (q : P (2*a+j)) :
    Lose a c (duo a c P i (2*a+j)) := by
  have := s.s.arith
  have eq : Fans.low a i (duo a c P i (2*a+j)) = Fans.low a i P := by
    apply popEq; intro t u v; rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega)
  refine f.one (twoLegal s.legal ..) ⟨⟨s.tail,?_⟩,?_⟩ hi ?_ ⟨⟨s.allB 0 (by omega),?_⟩,?_⟩
    (fun h => h.1.2 ?_) (misses s.s (absentA s _ (by omega)) hi) (eq ▸ b) ?_
  all_goals try unfold D; omega
  · intro t h; have w := ((duo_eq ..).mp h).2; unfold Gone D at w; omega
  have z : Fans.top a i (duo a c P i (2*a+j)) =
      pop (duo a c P i (2*a+j)) (2*a+i-m) (2*a+i) := by
    unfold Fans.top
    rw [popAdd _ (j:=2*a+i-m) (by omega) (by omega),pop0 (by
      intro t u v h; apply h.1.2; unfold D; omega),Nat.zero_add]
  have drop := popDrop (Q:=duo a c P i (2*a+j)) (show 2*a+i-m≤2*a+j by omega)
    (show 2*a+j<2*a+i by omega) q (by
      intro t u v; rw [duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega)
  omega

theorem oneAB (f : Pass a c) (s : Base a c k m P) (lo : m<i) (hi : i<a-c)
    (b : Fans.low a i P%2=0) (d : pop P (2*a+i-m) (2*a+j)%2=0)
    (l : 0<j) (r : j<i) (q : P (a+j)) :
    Lose a c (duo a c P i (a+j)) := by
  have := s.s.arith
  refine f.one (twoLegal s.legal ..) ⟨⟨s.tail,?_⟩,?_⟩ hi ?_ ⟨⟨s.allB 0 (by omega),?_⟩,?_⟩
    (fun h => h.1.2 ?_) (misses s.s (absentA s _ (by omega)) hi) ?_ ?_
  all_goals try unfold D; omega
  · intro t h; have w := ((duo_eq ..).mp h).2; unfold Gone D at w; omega
  · have drop := popDrop (Q:=duo a c P i (a+j)) (show a≤a+j by omega)
      (show a+j<a+i by omega) q (by
        intro t u v; rw [duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega)
    unfold Fans.low at *
    omega
  unfold Fans.top
  rw [popAdd _ (j:=2*a+j) (by omega) (by omega),pop0 (l:=2*a+j) (by
    intro t u v h; apply h.2; unfold D; omega),Nat.add_zero]
  by_cases h : i≤j+m
  · rw [popAdd _ (j:=2*a+i-m) (by omega) (by omega),pop0 (by
      intro t u v h; apply h.1.2; unfold D; omega),Nat.zero_add]
    rw [popEq (Q:=P) (by intro t u v; rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega))]
    exact d
  rw [pop0 (by intro t u v h; apply h.1.2; unfold D; omega)]


end
end UpperPass
