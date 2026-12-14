module

public import Border
public import EightTight

@[expose] public section

namespace ShortEight.Last
open Zebra Splice
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
def marks : Finset (Cell8 5) := {(3,0), (3,1), (3,2), (3,3), (3,4), (4,0), (4,1), (4,2), (4,3), (4,4)}
def ext : Finset (Cell8 5 × Cell8 5) := {((0,0),(2,3)), ((5,1),(7,4)), ((5,3),(7,0)), ((2,4),(5,2)), ((0,4),(2,1)), ((2,0),(5,2)), ((2,2),(5,0)), ((2,2),(5,4)), ((5,0),(7,3)), ((2,1),(5,3)), ((0,1),(2,4)), ((2,3),(5,1)), ((0,3),(2,0)), ((5,4),(7,1))}
theorem fit : Exact marks ext 34 := by constructor <;> decide +kernel
theorem deny (f : Fin 35 → Cell8 5) (p : IsPath Move f) (hc : col (f 0)=0) : False := by
  have e0 : Link f (0,0) (2,3) := outside p fit (by decide +kernel)
  have e1 : Link f (5,1) (7,4) := outside p fit (by decide +kernel)
  have e2 : Link f (5,3) (7,0) := outside p fit (by decide +kernel)
  have e3 : Link f (2,4) (5,2) := outside p fit (by decide +kernel)
  have e4 : Link f (0,4) (2,1) := outside p fit (by decide +kernel)
  have e5 : Link f (2,0) (5,2) := outside p fit (by decide +kernel)
  have e6 : Link f (2,2) (5,0) := outside p fit (by decide +kernel)
  have e7 : Link f (2,2) (5,4) := outside p fit (by decide +kernel)
  have e8 : Link f (5,0) (7,3) := outside p fit (by decide +kernel)
  have e9 : Link f (2,1) (5,3) := outside p fit (by decide +kernel)
  have e10 : Link f (0,1) (2,4) := outside p fit (by decide +kernel)
  have e11 : Link f (2,3) (5,1) := outside p fit (by decide +kernel)
  have e12 : Link f (0,3) (2,0) := outside p fit (by decide +kernel)
  have e13 : Link f (5,4) (7,1) := outside p fit (by decide +kernel)
  have hH0 : Link f (7,0) (5,3) ∧ Link f (7,0) (4,2) := by
    apply force p (internal (by decide) p (e2).rev (by rw [hc]; decide))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (7,0) q → q=(4,2) ∨ q=(5,3) := by decide +kernel
    rcases opts w mw with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have hH4 : Link f (7,4) (5,1) ∧ Link f (7,4) (4,2) := by
    apply force p (internal (by decide) p (e1).rev (by rw [hc]; decide))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (7,4) q → q=(4,2) ∨ q=(5,1) := by decide +kernel
    rcases opts w mw with rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
  have hA1 : Link f (0,1) (2,4) ∧ Link f (0,1) (3,3) := by
    apply force p (internal (by decide) p e10 (by rw [hc]; decide))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (0,1) q → q=(2,4) ∨ q=(3,3) := by decide +kernel
    rcases opts w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hA3 : Link f (0,3) (2,0) ∧ Link f (0,3) (3,1) := by
    apply force p (internal (by decide) p e12 (by rw [hc]; decide))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (0,3) q → q=(2,0) ∨ q=(3,1) := by decide +kernel
    rcases opts w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hD3 : Link f (3,3) (0,1) ∧ Link f (3,3) (6,1) := by
    apply force p (high p fit (by decide +kernel))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (3,3) q → q=(0,1) ∨ q=(1,0) ∨ q=(5,0) ∨ q=(6,1) := by decide +kernel
    rcases opts w mw with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · apply False.elim
      apply limited (y:=(3,3)) p (internal (by decide) p lw.rev (by rw [hc]; decide))
      intro w mw lw
      have opts : ∀ q : Cell8 5, Move (1,0) q → q=(3,3) ∨ q=(4,2) := by decide +kernel
      rcases opts w mw with rfl|rfl
      · rfl
      · exact False.elim (exclude p (hH0.2).rev (hH4.2).rev (by decide) lw)
    · exact False.elim (exclude p (e6).rev e8 (by decide) lw)
    · exact .inr rfl
  have hD1 : Link f (3,1) (0,3) ∧ Link f (3,1) (6,3) := by
    apply force p (high p fit (by decide +kernel))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (3,1) q → q=(0,3) ∨ q=(1,4) ∨ q=(5,4) ∨ q=(6,3) := by decide +kernel
    rcases opts w mw with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · apply False.elim
      apply limited (y:=(3,1)) p (internal (by decide) p lw.rev (by rw [hc]; decide))
      intro w mw lw
      have opts : ∀ q : Cell8 5, Move (1,4) q → q=(3,1) ∨ q=(4,2) := by decide +kernel
      rcases opts w mw with rfl|rfl
      · rfl
      · exact False.elim (exclude p (hH0.2).rev (hH4.2).rev (by decide) lw)
    · exact False.elim (exclude p (e7).rev e13 (by decide) lw)
    · exact .inr rfl
  have hG1 : Link f (6,1) (3,3) ∧ Link f (6,1) (4,4) := by
    apply force p (internal (by decide) p (hD3.2).rev (by rw [hc]; decide))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (6,1) q → q=(3,3) ∨ q=(4,4) := by decide +kernel
    rcases opts w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have hG3 : Link f (6,3) (3,1) ∧ Link f (6,3) (4,0) := by
    apply force p (internal (by decide) p (hD1.2).rev (by rw [hc]; decide))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (6,3) q → q=(3,1) ∨ q=(4,0) := by decide +kernel
    rcases opts w mw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have close : Link f (4,4) (1,2) ∨ Link f (4,4) (7,2) := by
    by_contra h
    apply limited (y:=(6,1)) p (high p fit (by decide +kernel) : Full f (4,4))
    intro w mw lw
    have opts : ∀ q : Cell8 5, Move (4,4) q → q=(1,2) ∨ q=(2,1) ∨ q=(6,1) ∨ q=(7,2) := by decide +kernel
    rcases opts w mw with rfl|rfl|rfl|rfl
    · exact False.elim (h (.inl lw))
    · exact False.elim (exclude p (e4).rev e9 (by decide) lw)
    · rfl
    · exact False.elim (h (.inr lw))
  obtain ⟨r,s0⟩ := start p (hG1.2).rev
  have s1 := advance p (hG1.2).rev hG1.1 (by decide) s0
  have s2 := advance p hG1.1 hD3.1 (by decide) s1
  have s3 := advance p hD3.1 hA1.1 (by decide) s2
  have s4 := advance p hA1.1 e3 (by decide) s3
  have s5 := advance p e3 (e5).rev (by decide) s4
  have s6 := advance p (e5).rev (hA3.1).rev (by decide) s5
  have s7 := advance p (hA3.1).rev (hD1.1).rev (by decide) s6
  have s8 := advance p (hD1.1).rev (hG3.1).rev (by decide) s7
  have s9 := advance p (hG3.1).rev hG3.2 (by decide) s8
  rcases close with h|h
  · have pair : Link f (1,2) (4,0) ∧ Link f (1,2) (4,4) := by
      apply force p (internal (by decide) p h.rev (by rw [hc]; decide))
      intro z hz _
      have opts : ∀ q : Cell8 5, Move (1,2) q → q=(4,0) ∨ q=(4,4) := by decide +kernel
      exact opts z hz
    have s10 := advance p hG3.2 pair.1.rev (by decide) s9
    have s11 := advance p pair.1.rev pair.2 (by decide) s10
    exact lt_irrefl _ s11.1
  · have pair : Link f (7,2) (4,0) ∧ Link f (7,2) (4,4) := by
      apply force p (internal (by decide) p h.rev (by rw [hc]; decide))
      intro z hz _
      have opts : ∀ q : Cell8 5, Move (7,2) q → q=(4,0) ∨ q=(4,4) := by decide +kernel
      exact opts z hz
    have s10 := advance p hG3.2 pair.1.rev (by decide) s9
    have s11 := advance p pair.1.rev pair.2 (by decide) s10
    exact lt_irrefl _ s11.1

theorem fullEight (n m : ℕ) : Physical.existsPath 8 n m ↔ m ≤ eight n := by
  by_cases h : n=5
  · subst n
    exact ⟨fun v => bound deny ((Physical.sameDomain _ _ _).mp v),fun v => (all8 5 m v).1⟩
  exact Border.allButFive n m h

#print axioms fit
#print axioms deny
#print axioms fullEight
end ShortEight.Last
