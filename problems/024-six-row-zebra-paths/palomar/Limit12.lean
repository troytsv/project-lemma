module

public import Tight

@[expose] public section

namespace ShortSix.Case12
open Zebra Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
def marks : Finset (Cell6 12) := {(2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (3,8), (3,9), (3,10), (3,11)}
def extEdges : Finset (Cell6 12 × Cell6 12) := {((1,0),(4,2)), ((1,1),(4,3)), ((1,2),(4,0)), ((1,2),(4,4)), ((1,3),(4,1)), ((1,3),(4,5)), ((1,4),(4,2)), ((1,4),(4,6)), ((1,5),(4,3)), ((1,5),(4,7)), ((1,6),(4,4)), ((1,6),(4,8)), ((1,7),(4,5)), ((1,7),(4,9)), ((1,8),(4,6)), ((1,8),(4,10)), ((1,9),(4,7)), ((1,9),(4,11)), ((1,10),(4,8)), ((1,11),(4,9))}
theorem fit : Exact marks extEdges 68 := by constructor <;> decide +kernel
theorem deny (f : Fin 69 → Cell6 12) (p : IsPath Move f) (_hc : Six.color (f 0) = 0) : False := by
  have e0 : Link f (1,0) (4,2) := outside p fit (by decide +kernel)
  have e1 : Link f (1,1) (4,3) := outside p fit (by decide +kernel)
  have e2 : Link f (1,2) (4,0) := outside p fit (by decide +kernel)
  have e3 : Link f (1,2) (4,4) := outside p fit (by decide +kernel)
  have e4 : Link f (1,3) (4,1) := outside p fit (by decide +kernel)
  have e5 : Link f (1,3) (4,5) := outside p fit (by decide +kernel)
  have e6 : Link f (1,4) (4,2) := outside p fit (by decide +kernel)
  have e7 : Link f (1,4) (4,6) := outside p fit (by decide +kernel)
  have e8 : Link f (1,5) (4,3) := outside p fit (by decide +kernel)
  have e9 : Link f (1,5) (4,7) := outside p fit (by decide +kernel)
  have e10 : Link f (1,6) (4,4) := outside p fit (by decide +kernel)
  have e11 : Link f (1,6) (4,8) := outside p fit (by decide +kernel)
  have e12 : Link f (1,7) (4,5) := outside p fit (by decide +kernel)
  have e13 : Link f (1,7) (4,9) := outside p fit (by decide +kernel)
  have e14 : Link f (1,8) (4,6) := outside p fit (by decide +kernel)
  have e15 : Link f (1,8) (4,10) := outside p fit (by decide +kernel)
  have e16 : Link f (1,9) (4,7) := outside p fit (by decide +kernel)
  have e17 : Link f (1,9) (4,11) := outside p fit (by decide +kernel)
  have e18 : Link f (1,10) (4,8) := outside p fit (by decide +kernel)
  have e19 : Link f (1,11) (4,9) := outside p fit (by decide +kernel)
  have hC1 : Link f (2,1) (0,4) ∧ Link f (2,1) (5,3) := by
    apply force p (high (x:=(2,1)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 12, Move (2,1) q → q=(0,4) ∨ q=(4,4) ∨ q=(5,3) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p (e3).rev (e10).rev (by decide) lw)
    · exact .inr rfl
  have hC11 : Link f (2,11) (0,8) ∧ Link f (2,11) (5,9) := by
    apply force p (high (x:=(2,11)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 12, Move (2,11) q → q=(0,8) ∨ q=(4,8) ∨ q=(5,9) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p (e11).rev (e18).rev (by decide) lw)
    · exact .inr rfl
  have hD0 : Link f (3,0) (0,2) ∧ Link f (3,0) (5,3) := by
    apply force p (high (x:=(3,0)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 12, Move (3,0) q → q=(0,2) ∨ q=(1,3) ∨ q=(5,3) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p e4 e5 (by decide) lw)
    · exact .inr rfl
  have hD10 : Link f (3,10) (0,8) ∧ Link f (3,10) (5,7) := by
    apply force p (high (x:=(3,10)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 12, Move (3,10) q → q=(0,8) ∨ q=(1,7) ∨ q=(5,7) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p e12 e13 (by decide) lw)
    · exact .inr rfl
  have hC5 : Link f (2,5) (0,2) ∧ Link f (2,5) (5,7) := by
    apply force p (high (x:=(2,5)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 12, Move (2,5) q → q=(0,2) ∨ q=(0,8) ∨ q=(4,2) ∨ q=(4,8) ∨ q=(5,3) ∨ q=(5,7) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p (hC11.1).rev (hD10.1).rev (by decide) lw)
    · exact False.elim (exclude p (e0).rev (e6).rev (by decide) lw)
    · exact False.elim (exclude p (e11).rev (e18).rev (by decide) lw)
    · exact False.elim (exclude p (hC1.2).rev (hD0.2).rev (by decide) lw)
    · exact .inr rfl
  have hD6 : Link f (3,6) (0,4) ∧ Link f (3,6) (5,9) := by
    apply force p (high (x:=(3,6)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 12, Move (3,6) q → q=(0,4) ∨ q=(0,8) ∨ q=(1,3) ∨ q=(1,9) ∨ q=(5,3) ∨ q=(5,9) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p (hC11.1).rev (hD10.1).rev (by decide) lw)
    · exact False.elim (exclude p e4 e5 (by decide) lw)
    · exact False.elim (exclude p e16 e17 (by decide) lw)
    · exact False.elim (exclude p (hC1.2).rev (hD0.2).rev (by decide) lw)
    · exact .inr rfl
  obtain ⟨r,s0⟩ := start p (hD0.1).rev
  have s1 := advance p (hD0.1).rev hD0.2 (by decide) s0
  have s2 := advance p hD0.2 (hC1.2).rev (by decide) s1
  have s3 := advance p (hC1.2).rev hC1.1 (by decide) s2
  have s4 := advance p hC1.1 (hD6.1).rev (by decide) s3
  have s5 := advance p (hD6.1).rev hD6.2 (by decide) s4
  have s6 := advance p hD6.2 (hC11.2).rev (by decide) s5
  have s7 := advance p (hC11.2).rev hC11.1 (by decide) s6
  have s8 := advance p hC11.1 (hD10.1).rev (by decide) s7
  have s9 := advance p (hD10.1).rev hD10.2 (by decide) s8
  have s10 := advance p hD10.2 (hC5.2).rev (by decide) s9
  have s11 := advance p (hC5.2).rev hC5.1 (by decide) s10
  exact lt_irrefl _ s11.1
theorem upper {k} (p : HasZebraPath 6 12 k) : k ≤ 68 := bound deny p
#print axioms fit
#print axioms upper
end ShortSix.Case12
