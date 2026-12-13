module

public import Tight

@[expose] public section

namespace ShortSix.Case11
open Zebra Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
def marks : Finset (Cell6 11) := {(2,0), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (3,0), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (3,7), (3,8), (3,9), (3,10)}
def extEdges : Finset (Cell6 11 × Cell6 11) := {((1,0),(4,2)), ((1,1),(4,3)), ((1,2),(4,0)), ((1,2),(4,4)), ((1,3),(4,1)), ((1,3),(4,5)), ((1,4),(4,2)), ((1,4),(4,6)), ((1,5),(4,3)), ((1,5),(4,7)), ((1,6),(4,4)), ((1,6),(4,8)), ((1,7),(4,5)), ((1,7),(4,9)), ((1,8),(4,6)), ((1,8),(4,10)), ((1,9),(4,7)), ((1,10),(4,8))}
theorem fit : Exact marks extEdges 62 := by constructor <;> decide +kernel
theorem deny (f : Fin 63 → Cell6 11) (p : IsPath Move f) (hc : Six.color (f 0) = 0) : False := by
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
  have e17 : Link f (1,10) (4,8) := outside p fit (by decide +kernel)
  have hB0 : Link f (1,0) (3,3) ∧ Link f (1,0) (4,2) := by
    apply force p (internal (by decide) p e0 (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (1,0) q → q=(3,3) ∨ q=(4,2) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hB10 : Link f (1,10) (3,7) ∧ Link f (1,10) (4,8) := by
    apply force p (internal (by decide) p e17 (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (1,10) q → q=(3,7) ∨ q=(4,8) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hE1 : Link f (4,1) (1,3) ∧ Link f (4,1) (2,4) := by
    apply force p (internal (by decide) p (e4).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (4,1) q → q=(1,3) ∨ q=(2,4) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hE9 : Link f (4,9) (1,7) ∧ Link f (4,9) (2,6) := by
    apply force p (internal (by decide) p (e13).rev (by rw [hc]; decide))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (4,9) q → q=(1,7) ∨ q=(2,6) := by decide +kernel
    rcases cover w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hC0 : Link f (2,0) (0,3) ∧ Link f (2,0) (5,2) := by
    apply force p (high (x:=(2,0)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (2,0) q → q=(0,3) ∨ q=(4,3) ∨ q=(5,2) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p (e1).rev (e8).rev (by decide) lw)
    · exact .inr rfl
  have hC10 : Link f (2,10) (0,7) ∧ Link f (2,10) (5,8) := by
    apply force p (high (x:=(2,10)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (2,10) q → q=(0,7) ∨ q=(4,7) ∨ q=(5,8) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p (e9).rev (e16).rev (by decide) lw)
    · exact .inr rfl
  have hD1 : Link f (3,1) (0,3) ∧ Link f (3,1) (5,4) := by
    apply force p (high (x:=(3,1)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (3,1) q → q=(0,3) ∨ q=(1,4) ∨ q=(5,4) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p e6 e7 (by decide) lw)
    · exact .inr rfl
  have hD9 : Link f (3,9) (0,7) ∧ Link f (3,9) (5,6) := by
    apply force p (high (x:=(3,9)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (3,9) q → q=(0,7) ∨ q=(1,6) ∨ q=(5,6) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl
    · exact .inl rfl
    · exact False.elim (exclude p e10 e11 (by decide) lw)
    · exact .inr rfl
  have hD5 : Link f (3,5) (5,2) ∧ Link f (3,5) (5,8) := by
    apply force p (high (x:=(3,5)) p fit (by decide +kernel))
    intro w mw lw
    have cover : ∀ q : Cell6 11, Move (3,5) q → q=(0,3) ∨ q=(0,7) ∨ q=(1,2) ∨ q=(1,8) ∨ q=(5,2) ∨ q=(5,8) := by decide +kernel
    rcases cover w mw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (exclude p (hC0.1).rev (hD1.1).rev (by decide) lw)
    · exact False.elim (exclude p (hC10.1).rev (hD9.1).rev (by decide) lw)
    · exact False.elim (exclude p e2 e3 (by decide) lw)
    · exact False.elim (exclude p e14 e15 (by decide) lw)
    · exact .inl rfl
    · exact .inr rfl
  by_cases a1 : Link f (2,4) (0,1)
  · have hA1 : Link f (0,1) (2,4) ∧ Link f (0,1) (3,3) := by
      apply force p (internal (by decide) p (a1).rev (by rw [hc]; decide))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (0,1) q → q=(2,4) ∨ q=(3,3) := by decide +kernel
      rcases cover w mw with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    have noF0 : ¬ Link f (2,2) (5,0) := by
      intro test
      apply limited (y:=(2,2)) p (internal (by decide) p test.rev (by rw [hc]; decide))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (5,0) q → q=(2,2) ∨ q=(3,3) := by decide +kernel
      rcases cover w mw with rfl|rfl
      · exact rfl
      · exact False.elim (exclude p (hA1.2).rev (hB0.1).rev (by decide) lw)
    have hC2 : Link f (2,2) (0,5) ∧ Link f (2,2) (5,4) := by
      apply force p (high (x:=(2,2)) p fit (by decide +kernel))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (2,2) q → q=(0,5) ∨ q=(4,5) ∨ q=(5,0) ∨ q=(5,4) := by decide +kernel
      rcases cover w mw with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact False.elim (exclude p (e5).rev (e12).rev (by decide) lw)
      · exact False.elim (noF0 lw)
      · exact .inr rfl
    have hC6 : Link f (2,6) (0,9) ∧ Link f (2,6) (4,9) := by
      apply force p (high (x:=(2,6)) p fit (by decide +kernel))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (2,6) q → q=(0,3) ∨ q=(0,9) ∨ q=(4,3) ∨ q=(4,9) ∨ q=(5,4) ∨ q=(5,8) := by decide +kernel
      rcases cover w mw with rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (exclude p (hC0.1).rev (hD1.1).rev (by decide) lw)
      · exact .inl rfl
      · exact False.elim (exclude p (e1).rev (e8).rev (by decide) lw)
      · exact .inr rfl
      · exact False.elim (exclude p (hC2.2).rev (hD1.2).rev (by decide) lw)
      · exact False.elim (exclude p (hC10.2).rev (hD5.2).rev (by decide) lw)
    have hA9 : Link f (0,9) (2,6) ∧ Link f (0,9) (3,7) := by
      apply force p (internal (by decide) p (hC6.1).rev (by rw [hc]; decide))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (0,9) q → q=(2,6) ∨ q=(3,7) := by decide +kernel
      rcases cover w mw with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    have noF10 : ¬ Link f (2,8) (5,10) := by
      intro test
      apply limited (y:=(2,8)) p (internal (by decide) p test.rev (by rw [hc]; decide))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (5,10) q → q=(2,8) ∨ q=(3,7) := by decide +kernel
      rcases cover w mw with rfl|rfl
      · exact rfl
      · exact False.elim (exclude p (hA9.2).rev (hB10.1).rev (by decide) lw)
    have hC8 : Link f (2,8) (0,5) ∧ Link f (2,8) (5,6) := by
      apply force p (high (x:=(2,8)) p fit (by decide +kernel))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (2,8) q → q=(0,5) ∨ q=(4,5) ∨ q=(5,6) ∨ q=(5,10) := by decide +kernel
      rcases cover w mw with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact False.elim (exclude p (e5).rev (e12).rev (by decide) lw)
      · exact .inr rfl
      · exact False.elim (noF10 lw)
    obtain ⟨r,s0⟩ := start p (hC2.2).rev
    have s1 := advance p (hC2.2).rev hC2.1 (by decide) s0
    have s2 := advance p hC2.1 (hC8.1).rev (by decide) s1
    have s3 := advance p (hC8.1).rev hC8.2 (by decide) s2
    have s4 := advance p hC8.2 (hD9.2).rev (by decide) s3
    have s5 := advance p (hD9.2).rev hD9.1 (by decide) s4
    have s6 := advance p hD9.1 (hC10.1).rev (by decide) s5
    have s7 := advance p (hC10.1).rev hC10.2 (by decide) s6
    have s8 := advance p hC10.2 (hD5.2).rev (by decide) s7
    have s9 := advance p (hD5.2).rev hD5.1 (by decide) s8
    have s10 := advance p hD5.1 (hC0.2).rev (by decide) s9
    have s11 := advance p (hC0.2).rev hC0.1 (by decide) s10
    have s12 := advance p hC0.1 (hD1.1).rev (by decide) s11
    have s13 := advance p (hD1.1).rev hD1.2 (by decide) s12
    exact lt_irrefl _ s13.1
  · have hC4 : Link f (2,4) (4,1) ∧ Link f (2,4) (5,6) := by
      apply force p (high (x:=(2,4)) p fit (by decide +kernel))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (2,4) q → q=(0,1) ∨ q=(0,7) ∨ q=(4,1) ∨ q=(4,7) ∨ q=(5,2) ∨ q=(5,6) := by decide +kernel
      rcases cover w mw with rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (a1 lw)
      · exact False.elim (exclude p (hC10.1).rev (hD9.1).rev (by decide) lw)
      · exact .inl rfl
      · exact False.elim (exclude p (e9).rev (e16).rev (by decide) lw)
      · exact False.elim (exclude p (hC0.2).rev (hD5.1).rev (by decide) lw)
      · exact .inr rfl
    have hC8 : Link f (2,8) (0,5) ∧ Link f (2,8) (5,10) := by
      apply force p (high (x:=(2,8)) p fit (by decide +kernel))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (2,8) q → q=(0,5) ∨ q=(4,5) ∨ q=(5,6) ∨ q=(5,10) := by decide +kernel
      rcases cover w mw with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact False.elim (exclude p (e5).rev (e12).rev (by decide) lw)
      · exact False.elim (exclude p (hC4.2).rev (hD9.2).rev (by decide) lw)
      · exact .inr rfl
    have hF10 : Link f (5,10) (2,8) ∧ Link f (5,10) (3,7) := by
      apply force p (internal (by decide) p (hC8.2).rev (by rw [hc]; decide))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (5,10) q → q=(2,8) ∨ q=(3,7) := by decide +kernel
      rcases cover w mw with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    have noA9 : ¬ Link f (2,6) (0,9) := by
      intro test
      apply limited (y:=(2,6)) p (internal (by decide) p test.rev (by rw [hc]; decide))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (0,9) q → q=(2,6) ∨ q=(3,7) := by decide +kernel
      rcases cover w mw with rfl|rfl
      · exact rfl
      · exact False.elim (exclude p (hB10.1).rev (hF10.2).rev (by decide) lw)
    have hC6 : Link f (2,6) (4,9) ∧ Link f (2,6) (5,4) := by
      apply force p (high (x:=(2,6)) p fit (by decide +kernel))
      intro w mw lw
      have cover : ∀ q : Cell6 11, Move (2,6) q → q=(0,3) ∨ q=(0,9) ∨ q=(4,3) ∨ q=(4,9) ∨ q=(5,4) ∨ q=(5,8) := by decide +kernel
      rcases cover w mw with rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (exclude p (hC0.1).rev (hD1.1).rev (by decide) lw)
      · exact False.elim (noA9 lw)
      · exact False.elim (exclude p (e1).rev (e8).rev (by decide) lw)
      · exact .inl rfl
      · exact .inr rfl
      · exact False.elim (exclude p (hC10.2).rev (hD5.2).rev (by decide) lw)
    obtain ⟨r,s0⟩ := start p (hC6.2).rev
    have s1 := advance p (hC6.2).rev hC6.1 (by decide) s0
    have s2 := advance p hC6.1 hE9.1 (by decide) s1
    have s3 := advance p hE9.1 e12 (by decide) s2
    have s4 := advance p e12 (e5).rev (by decide) s3
    have s5 := advance p (e5).rev (hE1.1).rev (by decide) s4
    have s6 := advance p (hE1.1).rev (hC4.1).rev (by decide) s5
    have s7 := advance p (hC4.1).rev hC4.2 (by decide) s6
    have s8 := advance p hC4.2 (hD9.2).rev (by decide) s7
    have s9 := advance p (hD9.2).rev hD9.1 (by decide) s8
    have s10 := advance p hD9.1 (hC10.1).rev (by decide) s9
    have s11 := advance p (hC10.1).rev hC10.2 (by decide) s10
    have s12 := advance p hC10.2 (hD5.2).rev (by decide) s11
    have s13 := advance p (hD5.2).rev hD5.1 (by decide) s12
    have s14 := advance p hD5.1 (hC0.2).rev (by decide) s13
    have s15 := advance p (hC0.2).rev hC0.1 (by decide) s14
    have s16 := advance p hC0.1 (hD1.1).rev (by decide) s15
    have s17 := advance p (hD1.1).rev hD1.2 (by decide) s16
    exact lt_irrefl _ s17.1
theorem upper {k} (p : HasZebraPath 6 11 k) : k ≤ 62 := bound deny p
#print axioms fit
#print axioms upper
end ShortSix.Case11
