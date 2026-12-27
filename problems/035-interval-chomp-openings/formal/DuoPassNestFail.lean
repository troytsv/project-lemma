import DuoPassNestAlt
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

theorem late (s : Bounds a c k m) (f : Room a c (3*a) P)
    (zero:P (3*a)) (cap:∀ z,P z→z<4*a) (one:¬P (3*a+1))
    (il:4≤i) (ie:i%2=0) (iu:i+4≤m)
    (bl:m-1≤b) (bu:b≤k+i+1) (q:Line a i b P) : ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have count : pop (CrestPass.hole a P) (m+1) (k+1)=(if m<b ∧ b≤k then 1 else 0) := by
    split
    · refine popSingle (x:=b) (by omega) (by omega)
        (by rw [CrestPass.hole,q.2 _ (by omega) (by omega)];omega) ?_
      intro j l u p;rw [CrestPass.hole,q.2 _ (by omega) (by omega)] at p;omega
    apply pop0;intro j l u p;rw [CrestPass.hole,q.2 _ (by omega) (by omega)] at p;omega
  refine Dawn.readFail s.toSize s.e (by omega) f zero (fun _ p=>Nat.le_of_lt (cap _ p))
    (by rw [count];split<;>omega) ?_
  intro n r d e _
  have g (z) (l:1≤z) (u:z≤m) : joint a k P z=F (ink P (3*a+z)) (ink P (3*a+(k+z))) := by
    rw [joint,onB.mpr (f.haveAt (2*a+z) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+z) (by omega) (by omega)),Nat.add_assoc];rfl
  have full (z) (l:i+1<z) (u:z≤m) (p:z≠b) : joint a k P z=solid := by
    rw [g _ (by omega) u,onB.mpr ((q.2 _ (by omega) (by omega)).mpr (by omega)),
      onB.mpr ((q.2 (k+z) (by omega) (by omega)).mpr (by omega))];rfl
  have miss (z) (l:z=b) (u:z≤m) : joint a k P z=behindH := by
    rw [g _ (by omega) u,
      offB.mpr (show ¬P (3*a+z) by rw [q.2 _ (by omega) (by omega)];omega),
      onB.mpr ((q.2 (k+z) (by omega) (by omega)).mpr (by omega))];rfl
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header]
  refine trail n il ie ?_ (offB.mpr one) ?_ ?_
    (offB.mpr (by rw [q.2 _ (by omega) (by omega)];omega))
    (onB.mpr ((q.2 i (by omega) (by omega)).mpr (by omega)))
    (fun j l u=>full _ l (by omega) (by omega))
  · rw [ite_eq_left (by omega),full (3+2*n+1) (by omega) (by omega) (by omega)]
    rw [count] at e
    by_cases t:m<b ∧ b≤k
    · rw [ite_eq_left t] at e;simp [rim] at e
      rw [full _ (by omega) (by omega) (by omega),full _ (by omega) (by omega) (by omega)]
      exact .inl (by rcases e with rfl|rfl <;>decide +kernel)
    rw [ite_eq_right t] at e;simp [rim] at e;subst r
    by_cases y:b=m
    · rw [miss _ (by omega) (by omega),full _ (by omega) (by omega) (by omega)]
      exact .inl (by decide +kernel)
    rw [full _ (by omega) (by omega) (by omega)]
    by_cases v:b=m-1
    · rw [miss _ (by omega) (by omega)]
      exact .inl (by decide +kernel)
    rw [full _ (by omega) (by omega) (by omega)]
    exact .inr (by decide +kernel)
  · intro z l u;rw [g z l (by omega)];rfl
  intro z l u e;simp only [joint,onB];rw [←Nat.add_assoc];exact q.1 z l u e

end Nest
#print axioms Nest.late
end
end Screen.DuoPass.Film
