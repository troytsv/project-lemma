import NearLineMiddlePassSpec
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

def tag (a n z : Nat) :=
  (z=3*a-3 ∧ (n=31 ∨ n=19)) ∨ (z=3*a-2 ∧ (n=31 ∨ n=19 ∨ n=22)) ∨
  (z=3*a-1 ∧ (n=31 ∨ n=22 ∨ n=28)) ∨ (z=3*a ∧ (n=31 ∨ n=28))

/-- The shorter C hole is at 2c−3. The adjacent D entries p,m can be absent together. -/
structure Line (a c n : Nat) (P : Board) : Prop extends Frame a c P where
  flag : n=16 ∨ n=19 ∨ n=22 ∨ n=28 ∨ n=31
  row : ∀ z,a≤z → z<2*a → P z
  third : ∀ z,2*a≤z → z<3*a-3 → (P z ↔ z≠2*a+(2*c-3))
  edge : ∀ z,3*a-3≤z → z≤3*a → (P z ↔ tag a n z)
  fourth : ∀ z,3*a<z → z<3*a+(2*c-3) → z≠3*a+(c-2) → z≠3*a+(c-1) → P z
  lock : P (3*a+(c-2)) ↔ P (3*a+(c-1))
  top : ∀ z, P z → z<3*a+(2*c-3) ∨ 4*a+(c-2)≤z ∧ z<4*a+(2*c-3)
  even : pop P (4*a) (5*a)%2=0

theorem stop (g : goodAt a c off (cut a c P x) y) : ¬goodAt a c off P x :=
  fun u=>(recursion.mp u.2).2 ⟨_,g⟩

namespace Line

theorem before (h : Line a c n P) (s : Size a c) (l : 2*a≤z) (u : z<2*a+(2*c-3)) : P z :=
  (h.third z l (by have :=s.width;have :=s.offset;omega)).mpr (by omega)

theorem bc (h : Line a c n P) (s : Size a c) : rowBC a c P := by
  have :=s.width;have :=s.offset
  intro z l u
  by_cases g:z<2*a
  · exact h.row _ l g
  exact h.before s (by omega) (by omega)

theorem last (h : Line a c n P) (s : Size a c) :
    (P (3*a-3) ↔ n=31 ∨ n=19) ∧ (P (3*a-2) ↔ n=31 ∨ n=19 ∨ n=22) ∧
    (P (3*a-1) ↔ n=31 ∨ n=22 ∨ n=28) ∧ (P (3*a) ↔ n=31 ∨ n=28) := by
  have :=s.width;have :=s.offset
  refine ⟨?_,?_,?_,?_⟩ <;> rw [h.edge _ (by omega) (by omega)] <;> unfold tag <;> omega

theorem guard (h : Line a c n P) (s : Size a c) (u : x<a) : ¬goodAt a c off P x := by
  have :=s.width;have :=s.offset
  intro g
  exact stop (repliesA s h.field h.base (fun _ j=>h.row _ (by omega) (by omega)) g.1 u) g

theorem above (h : Line a c n P) (s : Size a c) (p : P z) (u : z<4*a) :
    z<3*a+(2*c-3) := by
  have := h.top z p;have :=s.offset
  omega

end Line

end
end NearPass.Fans
