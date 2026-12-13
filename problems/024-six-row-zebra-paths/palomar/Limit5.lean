module

public import Tight

@[expose] public section

namespace ShortSix.Case5
open Zebra Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
def marks : Finset (Cell6 5) := {(2,0), (2,1), (2,2), (2,3), (2,4), (3,0), (3,1), (3,2), (3,3), (3,4)}
def extEdges : Finset (Cell6 5 × Cell6 5) := {((1,0),(4,2)), ((1,1),(4,3)), ((1,2),(4,0)), ((1,2),(4,4)), ((1,3),(4,1)), ((1,4),(4,2))}
theorem fit : Exact marks extEdges 26 := by constructor <;> decide +kernel
theorem deny (f : Fin 27 → Cell6 5) (p : IsPath Move f) (hc : Six.color (f 0) = 0) : False := by
  have e0 : Link f (1,0) (4,2) := outside p fit (by decide +kernel)
  have e1 : Link f (1,1) (4,3) := outside p fit (by decide +kernel)
  have e2 : Link f (1,2) (4,0) := outside p fit (by decide +kernel)
  have e3 : Link f (1,2) (4,4) := outside p fit (by decide +kernel)
  have e4 : Link f (1,3) (4,1) := outside p fit (by decide +kernel)
  have e5 : Link f (1,4) (4,2) := outside p fit (by decide +kernel)
  have hB0 : Link f (1,0) (3,3) ∧ Link f (1,0) (4,2) := by
    apply force p (internal (by decide) p e0 (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 5, Move (1,0) q → q=(3,3) ∨ q=(4,2) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hB4 : Link f (1,4) (3,1) ∧ Link f (1,4) (4,2) := by
    apply force p (internal (by decide) p e5 (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 5, Move (1,4) q → q=(3,1) ∨ q=(4,2) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hC2 : Link f (2,2) (5,0) ∧ Link f (2,2) (5,4) := by
    apply force p (high (x:=(2,2)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 5, Move (2,2) q → q=(5,0) ∨ q=(5,4) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hF0 : Link f (5,0) (2,2) ∧ Link f (5,0) (3,3) := by
    apply force p (internal (by decide) p (hC2.1).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 5, Move (5,0) q → q=(2,2) ∨ q=(3,3) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hF4 : Link f (5,4) (2,2) ∧ Link f (5,4) (3,1) := by
    apply force p (internal (by decide) p (hC2.2).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 5, Move (5,4) q → q=(2,2) ∨ q=(3,1) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨r,s0⟩ := start p hB0.2
  have s1 := advance p hB0.2 (hB4.2).rev (by decide) s0
  have s2 := advance p (hB4.2).rev hB4.1 (by decide) s1
  have s3 := advance p hB4.1 (hF4.2).rev (by decide) s2
  have s4 := advance p (hF4.2).rev hF4.1 (by decide) s3
  have s5 := advance p hF4.1 (hF0.1).rev (by decide) s4
  have s6 := advance p (hF0.1).rev hF0.2 (by decide) s5
  have s7 := advance p hF0.2 (hB0.1).rev (by decide) s6
  exact lt_irrefl _ s7.1
theorem upper {k} (p : HasZebraPath 6 5 k) : k ≤ 26 := bound deny p
#print axioms fit
#print axioms upper
end ShortSix.Case5
