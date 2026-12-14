module

public import Tight

@[expose] public section

namespace ShortSix.Case9
open Zebra Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
def marks : Finset (Cell6 9) := {(0,3), (0,5), (1,2), (1,4), (1,6), (2,1), (2,3), (2,4), (2,5), (2,7), (3,0), (3,2), (3,3), (3,4), (3,5), (3,6), (3,8), (4,3), (4,5), (5,4)}
def extEdges : Finset (Cell6 9 × Cell6 9) := {((1,0),(4,2)), ((1,3),(4,1)), ((1,5),(4,7)), ((1,8),(4,6)), ((2,0),(5,2)), ((2,2),(5,0)), ((2,6),(5,8)), ((2,8),(5,6))}
theorem fit : Exact marks extEdges 48 := by constructor <;> decide +kernel
theorem deny (f : Fin 49 → Cell6 9) (p : IsPath Move f) (hc : Six.color (f 0) = 0) : False := by
  have e0 : Link f (1,0) (4,2) := outside p fit (by decide +kernel)
  have e1 : Link f (1,3) (4,1) := outside p fit (by decide +kernel)
  have e2 : Link f (1,5) (4,7) := outside p fit (by decide +kernel)
  have e3 : Link f (1,8) (4,6) := outside p fit (by decide +kernel)
  have e4 : Link f (2,0) (5,2) := outside p fit (by decide +kernel)
  have e5 : Link f (2,2) (5,0) := outside p fit (by decide +kernel)
  have e6 : Link f (2,6) (5,8) := outside p fit (by decide +kernel)
  have e7 : Link f (2,8) (5,6) := outside p fit (by decide +kernel)
  have hB8 : Link f (1,8) (3,5) ∧ Link f (1,8) (4,6) := by
    apply force p (internal (by decide) p e3 (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 9, Move (1,8) q → q=(3,5) ∨ q=(4,6) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hE1 : Link f (4,1) (1,3) ∧ Link f (4,1) (2,4) := by
    apply force p (internal (by decide) p (e1).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 9, Move (4,1) q → q=(1,3) ∨ q=(2,4) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hE7 : Link f (4,7) (1,5) ∧ Link f (4,7) (2,4) := by
    apply force p (internal (by decide) p (e2).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 9, Move (4,7) q → q=(1,5) ∨ q=(2,4) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hF8 : Link f (5,8) (2,6) ∧ Link f (5,8) (3,5) := by
    apply force p (internal (by decide) p (e6).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 9, Move (5,8) q → q=(2,6) ∨ q=(3,5) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  apply limited (y:=(2,0)) p (internal (by decide) p (e4).rev (by rw [hc]; decide))
  intro w mw lw
  have cover : ∀ q : Cell6 9, Move (5,2) q → q=(2,0) ∨ q=(2,4) ∨ q=(3,5) := by decide +kernel
  rcases cover w mw with rfl|rfl|rfl
  · exact rfl
  · exact False.elim (exclude p (hE1.2).rev (hE7.2).rev (by decide) lw)
  · exact False.elim (exclude p (hB8.1).rev (hF8.2).rev (by decide) lw)
theorem upper {k} (p : HasZebraPath 6 9 k) : k ≤ 48 := bound deny p
#print axioms fit
#print axioms upper
end ShortSix.Case9
