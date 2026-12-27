import TiltNestInitial
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000


theorem nestAnswer (s : Bounds a c k m) (f : Room a c (3*a) P)
    (l : 3≤g) (u : g+2≤h) (w : h≤m-2) (e : g%2=1) (o : h%2=0)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠g ∧ z≠k+h ∧ z≠k+m))
    (cap : ∀ z,P z → 4*a<z → 4*a+k+g<z ∧ z<4*a+k+h)
    (ev : ys a k P%2=0) : Answer a c P (3*a-1) (3*a-2) := by
  refine Croft.initial (b:=1) s f l u w e o (.inl rfl) (by omega) ?_ cap ev
  intro z v;rw [q _ v];omega

theorem nest (s : Bounds a c k m) (f : Room a c (3*a) P)
    (l : 3≤g) (u : g+2≤h) (w : h≤m-2) (e : g%2=1) (o : h%2=0)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠g ∧ z≠k+h ∧ z≠k+m))
    (cap : ∀ z,P z → 4*a<z → 4*a+k+g<z ∧ z<4*a+k+h)
    (ev : ys a k P%2=0) : ¬goodAt a c off P (3*a-1) :=
  (nestAnswer s f l u w e o q cap ev).reject

theorem nestTwoAnswer (s : Bounds a c k m) (f : Room a c (3*a) P)
    (l : 5≤g) (u : g+3≤h) (w : h≤m-2) (e : g%2=1) (o : h%2=0)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠3 ∧ z≠g ∧ z≠k+h ∧ z≠k+m))
    (cap : ∀ z,P z → 4*a<z → 4*a+k+g<z ∧ z<4*a+k+h)
    (ev : ys a k P%2=0) : Answer a c P (3*a-1) (3*a-2) := by
  refine Croft.initial (g:=g) (b:=3) s f (by omega) (by omega) w e o (.inr rfl) (by omega) ?_ cap ev
  intro z v;rw [q _ v];omega

theorem nestTwo (s : Bounds a c k m) (f : Room a c (3*a) P)
    (l : 5≤g) (u : g+3≤h) (w : h≤m-2) (e : g%2=1) (o : h%2=0)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠3 ∧ z≠g ∧ z≠k+h ∧ z≠k+m))
    (cap : ∀ z,P z → 4*a<z → 4*a+k+g<z ∧ z<4*a+k+h)
    (ev : ys a k P%2=0) : ¬goodAt a c off P (3*a-1) :=
  (nestTwoAnswer s f l u w e o q cap ev).reject

#print axioms nestAnswer
#print axioms nest
#print axioms nestTwoAnswer
#print axioms nestTwo

end
end Screen.DuoPass.FifthHigh

