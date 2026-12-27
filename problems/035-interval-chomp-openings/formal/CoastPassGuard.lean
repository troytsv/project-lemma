import CoastPassAttack
import CoastPassRAttack
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (lo : 3≤i) (hi : i<n) (oi : i%2=1)
    (flag : j=k ∨ j=n-1 ∧ i<j ∨ i=n-1 ∧ k≤j)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
include s e l w f lo hi oi flag q


theorem guard (x : Nat) (u : x≤3*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.odd
  have before (z) (d : z<i) : P (3*a+z) :=
    (q _ (by omega)).mpr ⟨by omega,by omega,.inl (by omega)⟩
  have g : Room a c (3*a+1) P := by
    refine ⟨f.toReady,?_⟩
    intro z b h
    by_cases d : z<3*a
    · exact f.haveAt _ b d
    rw [show z=3*a+0 by omega]
    exact before _ (by omega)
  by_cases z : x=3*a
  · subst x;exact (zero s e g (by omega)).reject
  by_cases h : x<2*a
  · intro y;exact g.clear s (by omega) ⟨x,h,y⟩
  have di (d) (u : 1≤d) (v : d≤i) :=
    pairD s e f u (by omega) fun z t=>before z (by omega)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  by_cases a₀ : t=0
  · subst t;exact (basePair s e f).reject
  by_cases b : t=n
  · subst t;exact ((basePair s e f).flip (by unfold D;omega)).reject
  by_cases d : t≤i
  · exact (di t (by omega) d).reject
  by_cases y : t<n
  · by_cases g : t%2=0
    · exact (attackEven s e l w f lo hi oi flag q (by omega) y g).reject
    exact (attackOdd s e l w f lo hi oi flag q (by omega) y (by omega)).reject
  by_cases v : t≤k
  · exact (plain s e f (by omega) v).reject
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤t)
  by_cases p : r≤i
  · rw [←Nat.add_assoc]
    exact ((di r (by omega) p).flip (by unfold D;omega)).reject
  by_cases h₀ : (r=n ∧ j≠n-1) ∨ (r<n ∧ j=n-1)
  · exact (attackNorth s e l w f lo hi oi flag q (t:=r) (by omega) (by omega)
      (.inl rfl) (by omega)).reject
  exact (attackNorth s e l w f lo hi oi flag q (t:=r) (y:=k-1) (by omega) (by omega)
      (.inr (by omega)) (by omega)).reject

#print axioms guard
end
end Current.Wide.Arch.CoastPass
