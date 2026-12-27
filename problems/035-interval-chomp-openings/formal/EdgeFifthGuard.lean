import EdgeFifthD
import EdgeFifthN
namespace Current.Wide.Arch.EdgeFifth
open Interval Watch Profile CrestRead CoastPass
noncomputable section
variable {a c k n i j r m x y t : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable (s : Size a c k n) (e : n%2=0) (l : 10≤n) (w : 3*n≤k+1)
    (f : Room a c (3*a) P) (lo : 2≤i) (hi : i≤n)
    (flag : j=n+2 ∨ j=k ∨ a≤j)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
include s e l w f lo hi flag q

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
  · subst x;exact (CoastPass.zero s e g (by omega)).reject
  by_cases h : x<2*a
  · intro y;exact g.clear s (by omega) ⟨x,h,y⟩
  have di (d) (u : 1≤d) (v : d≤i) :=
    pairD s e f u (by omega) fun z t=>before z (by omega)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  by_cases a₀ : t=0
  · subst t;exact (CoastPass.basePair s e f).reject
  by_cases b : t=n
  · subst t;exact ((CoastPass.basePair s e f).flip (by unfold D;omega)).reject
  by_cases d : t≤i
  · exact (di t (by omega) d).reject
  by_cases y : t<n
  · by_cases g : t%2=0
    · exact (smallReply s e l w f lo hi flag q (by omega) y (.inl ⟨rfl,g⟩)).reject
    exact (smallReply s e l w f lo hi flag q (by omega) y (.inr ⟨rfl,by omega⟩)).reject
  by_cases v : t≤k
  · exact (plain s e f (by omega) v).reject
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤t)
  by_cases p : r≤i
  · rw [←Nat.add_assoc]
    exact ((di r (by omega) p).flip (by unfold D;omega)).reject
  by_cases z : j=n+2 ∧ r<n ∨ j≠n+2 ∧ r=n
  · exact (northReply s e l w f lo hi flag q (t:=r) (by omega) (by omega)
      (.inl rfl) (by omega)).reject
  exact (northReply s e l w f lo hi flag q (t:=r) (y:=k-1) (by omega) (by omega)
      (.inr (by omega)) (by omega)).reject
#print axioms guard
end
end Current.Wide.Arch.EdgeFifth
