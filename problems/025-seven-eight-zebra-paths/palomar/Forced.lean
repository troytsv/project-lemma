module

public import Propagation

@[expose] public section

namespace Narrow
open Zebra
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem need0 {f : I → V} (p : IsPath Move f) : Six.color (f 0) = 0 := by
  by_contra miss
  have o0 : Link f (1, 1) (4, 3) := outside p (by decide +kernel)
  have o2 : Link f (1, 5) (4, 3) := outside p (by decide +kernel)
  have h1 : Link f (2, 0) (0, 3) ∧ Link f (2, 0) (5, 2) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 0) q → q = (0, 3) ∨ q = (5, 2) ∨ q = (4, 3) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o0).rev (o2).rev (by decide) lw)
  have o8 : Link f (1, 7) (4, 9) := outside p (by decide +kernel)
  have o10 : Link f (1, 11) (4, 9) := outside p (by decide +kernel)
  have h2 : Link f (2, 12) (0, 9) ∧ Link f (2, 12) (5, 10) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 12) q → q = (0, 9) ∨ q = (5, 10) ∨ q = (4, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o8).rev (o10).rev (by decide) lw)
  have o16 : Link f (1, 3) (4, 1) := outside p (by decide +kernel)
  have o18 : Link f (1, 3) (4, 5) := outside p (by decide +kernel)
  have h3 : Link f (3, 0) (5, 3) ∧ Link f (3, 0) (0, 2) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 0) q → q = (5, 3) ∨ q = (0, 2) ∨ q = (1, 3) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o16 o18 (by decide) lw)
  have o24 : Link f (1, 9) (4, 7) := outside p (by decide +kernel)
  have o26 : Link f (1, 9) (4, 11) := outside p (by decide +kernel)
  have h4 : Link f (3, 12) (5, 9) ∧ Link f (3, 12) (0, 10) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 12) q → q = (5, 9) ∨ q = (0, 10) ∨ q = (1, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o24 o26 (by decide) lw)
  have o32 : Link f (1, 2) (4, 4) := outside p (by decide +kernel)
  have o34 : Link f (1, 6) (4, 4) := outside p (by decide +kernel)
  have h5 : Link f (2, 1) (0, 4) ∧ Link f (2, 1) (5, 3) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 1) q → q = (0, 4) ∨ q = (5, 3) ∨ q = (4, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o32).rev (o34).rev (by decide) lw)
  have o40 : Link f (1, 6) (4, 8) := outside p (by decide +kernel)
  have o42 : Link f (1, 10) (4, 8) := outside p (by decide +kernel)
  have h6 : Link f (2, 11) (0, 8) ∧ Link f (2, 11) (5, 9) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 11) q → q = (0, 8) ∨ q = (5, 9) ∨ q = (4, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o40).rev (o42).rev (by decide) lw)
  have o48 : Link f (1, 4) (4, 2) := outside p (by decide +kernel)
  have o50 : Link f (1, 4) (4, 6) := outside p (by decide +kernel)
  have h7 : Link f (3, 1) (5, 4) ∧ Link f (3, 1) (0, 3) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 1) q → q = (5, 4) ∨ q = (0, 3) ∨ q = (1, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o48 o50 (by decide) lw)
  have o56 : Link f (1, 8) (4, 6) := outside p (by decide +kernel)
  have o58 : Link f (1, 8) (4, 10) := outside p (by decide +kernel)
  have h8 : Link f (3, 11) (5, 8) ∧ Link f (3, 11) (0, 9) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 11) q → q = (5, 8) ∨ q = (0, 9) ∨ q = (1, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o56 o58 (by decide) lw)
  have h9 : Link f (2, 6) (5, 4) ∧ Link f (2, 6) (5, 8) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 6) q → q = (5, 4) ∨ q = (5, 8) ∨ q = (0, 3) ∨ q = (0, 9) ∨ q = (4, 3) ∨ q = (4, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h1.1).rev (h7.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h2.1).rev (h8.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o0).rev (o2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o8).rev (o10).rev (by decide) lw)
  have h10 : Link f (3, 6) (0, 4) ∧ Link f (3, 6) (0, 8) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 6) q → q = (0, 4) ∨ q = (0, 8) ∨ q = (1, 3) ∨ q = (1, 9) ∨ q = (5, 3) ∨ q = (5, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o16 o18 (by decide) lw)
    · subst w; exact False.elim (exclude p o24 o26 (by decide) lw)
    · subst w; exact False.elim (exclude p (h5.2).rev (h3.1).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h6.2).rev (h4.1).rev (by decide) lw)
  have o72 : Link f (1, 7) (4, 5) := outside p (by decide +kernel)
  have h11 : Link f (2, 2) (0, 5) ∧ Link f (2, 2) (5, 0) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 2) q → q = (0, 5) ∨ q = (5, 0) ∨ q = (4, 5) ∨ q = (5, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o18).rev (o72).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.1).rev (h7.1).rev (by decide) lw)
  have o78 : Link f (1, 5) (4, 7) := outside p (by decide +kernel)
  have h12 : Link f (2, 10) (0, 7) ∧ Link f (2, 10) (5, 12) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 10) q → q = (0, 7) ∨ q = (5, 12) ∨ q = (4, 7) ∨ q = (5, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o78).rev (o24).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.2).rev (h8.1).rev (by decide) lw)
  have h13 : Link f (3, 2) (5, 5) ∧ Link f (3, 2) (0, 0) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 2) q → q = (5, 5) ∨ q = (0, 0) ∨ q = (0, 4) ∨ q = (1, 5) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h5.1).rev (h10.1).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o2 o78 (by decide) lw)
  have h14 : Link f (3, 10) (5, 7) ∧ Link f (3, 10) (0, 12) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 10) q → q = (5, 7) ∨ q = (0, 12) ∨ q = (0, 8) ∨ q = (1, 7) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h6.1).rev (h10.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o72 o8 (by decide) lw)
  have o92 : Link f (1, 0) (4, 2) := outside p (by decide +kernel)
  have h15 : Link f (2, 5) (0, 2) ∧ Link f (2, 5) (5, 7) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 5) q → q = (0, 2) ∨ q = (5, 7) ∨ q = (0, 8) ∨ q = (4, 2) ∨ q = (4, 8) ∨ q = (5, 3) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h6.1).rev (h10.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o92).rev (o48).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o40).rev (o42).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h5.2).rev (h3.1).rev (by decide) lw)
  have o98 : Link f (1, 12) (4, 10) := outside p (by decide +kernel)
  have h16 : Link f (2, 7) (0, 10) ∧ Link f (2, 7) (5, 5) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 7) q → q = (0, 10) ∨ q = (5, 5) ∨ q = (0, 4) ∨ q = (4, 4) ∨ q = (4, 10) ∨ q = (5, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h5.1).rev (h10.1).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o32).rev (o34).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o58).rev (o98).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h6.2).rev (h4.1).rev (by decide) lw)
  have o104 : Link f (1, 2) (4, 0) := outside p (by decide +kernel)
  have h17 : Link f (3, 5) (5, 2) ∧ Link f (3, 5) (0, 7) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 5) q → q = (5, 2) ∨ q = (0, 7) ∨ q = (0, 3) ∨ q = (1, 2) ∨ q = (1, 8) ∨ q = (5, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h1.1).rev (h7.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o104 o32 (by decide) lw)
    · subst w; exact False.elim (exclude p o56 o58 (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.2).rev (h8.1).rev (by decide) lw)
  have o110 : Link f (1, 10) (4, 12) := outside p (by decide +kernel)
  have h18 : Link f (3, 7) (5, 10) ∧ Link f (3, 7) (0, 5) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 7) q → q = (5, 10) ∨ q = (0, 5) ∨ q = (0, 9) ∨ q = (1, 4) ∨ q = (1, 10) ∨ q = (5, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h2.1).rev (h8.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o48 o50 (by decide) lw)
    · subst w; exact False.elim (exclude p o42 o110 (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.1).rev (h7.1).rev (by decide) lw)
  have h19 : Link f (0, 0) (3, 2) ∧ Link f (0, 0) (2, 3) := by
    refine force p (internal p (h13.2).rev (show Six.color (f 0) ≠ 0 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (0, 0) q → q = (3, 2) ∨ q = (2, 3) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  have h20 : Link f (0, 12) (3, 10) ∧ Link f (0, 12) (2, 9) := by
    refine force p (internal p (h14.2).rev (show Six.color (f 0) ≠ 0 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (0, 12) q → q = (3, 10) ∨ q = (2, 9) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  have h21 : Link f (4, 12) (1, 10) ∧ Link f (4, 12) (2, 9) := by
    refine force p (internal p (o110).rev (show Six.color (f 0) ≠ 0 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (4, 12) q → q = (1, 10) ∨ q = (2, 9) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  have h22 : Link f (4, 0) (1, 2) ∧ Link f (4, 0) (2, 3) := by
    refine force p (internal p (o104).rev (show Six.color (f 0) ≠ 0 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (4, 0) q → q = (1, 2) ∨ q = (2, 3) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  obtain ⟨r,s0⟩ := start p h19.1
  have s1 := advance p h19.1 h13.1 (by decide) s0
  have s2 := advance p h13.1 (h16.2).rev (by decide) s1
  have s3 := advance p (h16.2).rev h16.1 (by decide) s2
  have s4 := advance p h16.1 (h4.2).rev (by decide) s3
  have s5 := advance p (h4.2).rev h4.1 (by decide) s4
  have s6 := advance p h4.1 (h6.2).rev (by decide) s5
  have s7 := advance p (h6.2).rev h6.1 (by decide) s6
  have s8 := advance p h6.1 (h10.2).rev (by decide) s7
  have s9 := advance p (h10.2).rev h10.1 (by decide) s8
  have s10 := advance p h10.1 (h5.1).rev (by decide) s9
  have s11 := advance p (h5.1).rev h5.2 (by decide) s10
  have s12 := advance p h5.2 (h3.1).rev (by decide) s11
  have s13 := advance p (h3.1).rev h3.2 (by decide) s12
  have s14 := advance p h3.2 (h15.1).rev (by decide) s13
  have s15 := advance p (h15.1).rev h15.2 (by decide) s14
  have s16 := advance p h15.2 (h14.1).rev (by decide) s15
  have s17 := advance p (h14.1).rev (h20.1).rev (by decide) s16
  have s18 := advance p (h20.1).rev h20.2 (by decide) s17
  have s19 := advance p h20.2 (h21.2).rev (by decide) s18
  have s20 := advance p (h21.2).rev h21.1 (by decide) s19
  have s21 := advance p h21.1 o42 (by decide) s20
  have s22 := advance p o42 (o40).rev (by decide) s21
  have s23 := advance p (o40).rev o34 (by decide) s22
  have s24 := advance p o34 (o32).rev (by decide) s23
  have s25 := advance p (o32).rev (h22.1).rev (by decide) s24
  have s26 := advance p (h22.1).rev h22.2 (by decide) s25
  have s27 := advance p h22.2 (h19.2).rev (by decide) s26
  exact lt_irrefl _ s27.1

theorem need1 {f : I → V} (p : IsPath Move f) : Six.color (f 0) = 1 := by
  by_contra miss
  have o0 : Link f (1, 1) (4, 3) := outside p (by decide +kernel)
  have o2 : Link f (1, 5) (4, 3) := outside p (by decide +kernel)
  have h1 : Link f (2, 0) (0, 3) ∧ Link f (2, 0) (5, 2) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 0) q → q = (0, 3) ∨ q = (5, 2) ∨ q = (4, 3) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o0).rev (o2).rev (by decide) lw)
  have o8 : Link f (1, 7) (4, 9) := outside p (by decide +kernel)
  have o10 : Link f (1, 11) (4, 9) := outside p (by decide +kernel)
  have h2 : Link f (2, 12) (0, 9) ∧ Link f (2, 12) (5, 10) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 12) q → q = (0, 9) ∨ q = (5, 10) ∨ q = (4, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o8).rev (o10).rev (by decide) lw)
  have o16 : Link f (1, 3) (4, 1) := outside p (by decide +kernel)
  have o18 : Link f (1, 3) (4, 5) := outside p (by decide +kernel)
  have h3 : Link f (3, 0) (5, 3) ∧ Link f (3, 0) (0, 2) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 0) q → q = (5, 3) ∨ q = (0, 2) ∨ q = (1, 3) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o16 o18 (by decide) lw)
  have o24 : Link f (1, 9) (4, 7) := outside p (by decide +kernel)
  have o26 : Link f (1, 9) (4, 11) := outside p (by decide +kernel)
  have h4 : Link f (3, 12) (5, 9) ∧ Link f (3, 12) (0, 10) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 12) q → q = (5, 9) ∨ q = (0, 10) ∨ q = (1, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o24 o26 (by decide) lw)
  have o32 : Link f (1, 2) (4, 4) := outside p (by decide +kernel)
  have o34 : Link f (1, 6) (4, 4) := outside p (by decide +kernel)
  have h5 : Link f (2, 1) (0, 4) ∧ Link f (2, 1) (5, 3) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 1) q → q = (0, 4) ∨ q = (5, 3) ∨ q = (4, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o32).rev (o34).rev (by decide) lw)
  have o40 : Link f (1, 6) (4, 8) := outside p (by decide +kernel)
  have o42 : Link f (1, 10) (4, 8) := outside p (by decide +kernel)
  have h6 : Link f (2, 11) (0, 8) ∧ Link f (2, 11) (5, 9) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 11) q → q = (0, 8) ∨ q = (5, 9) ∨ q = (4, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o40).rev (o42).rev (by decide) lw)
  have o48 : Link f (1, 4) (4, 2) := outside p (by decide +kernel)
  have o50 : Link f (1, 4) (4, 6) := outside p (by decide +kernel)
  have h7 : Link f (3, 1) (5, 4) ∧ Link f (3, 1) (0, 3) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 1) q → q = (5, 4) ∨ q = (0, 3) ∨ q = (1, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o48 o50 (by decide) lw)
  have o56 : Link f (1, 8) (4, 6) := outside p (by decide +kernel)
  have o58 : Link f (1, 8) (4, 10) := outside p (by decide +kernel)
  have h8 : Link f (3, 11) (5, 8) ∧ Link f (3, 11) (0, 9) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 11) q → q = (5, 8) ∨ q = (0, 9) ∨ q = (1, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o56 o58 (by decide) lw)
  have h9 : Link f (2, 6) (5, 4) ∧ Link f (2, 6) (5, 8) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 6) q → q = (5, 4) ∨ q = (5, 8) ∨ q = (0, 3) ∨ q = (0, 9) ∨ q = (4, 3) ∨ q = (4, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h1.1).rev (h7.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h2.1).rev (h8.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o0).rev (o2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o8).rev (o10).rev (by decide) lw)
  have h10 : Link f (3, 6) (0, 4) ∧ Link f (3, 6) (0, 8) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 6) q → q = (0, 4) ∨ q = (0, 8) ∨ q = (1, 3) ∨ q = (1, 9) ∨ q = (5, 3) ∨ q = (5, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p o16 o18 (by decide) lw)
    · subst w; exact False.elim (exclude p o24 o26 (by decide) lw)
    · subst w; exact False.elim (exclude p (h5.2).rev (h3.1).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h6.2).rev (h4.1).rev (by decide) lw)
  have o72 : Link f (1, 7) (4, 5) := outside p (by decide +kernel)
  have h11 : Link f (2, 2) (0, 5) ∧ Link f (2, 2) (5, 0) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 2) q → q = (0, 5) ∨ q = (5, 0) ∨ q = (4, 5) ∨ q = (5, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o18).rev (o72).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.1).rev (h7.1).rev (by decide) lw)
  have o78 : Link f (1, 5) (4, 7) := outside p (by decide +kernel)
  have h12 : Link f (2, 10) (0, 7) ∧ Link f (2, 10) (5, 12) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 10) q → q = (0, 7) ∨ q = (5, 12) ∨ q = (4, 7) ∨ q = (5, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (o78).rev (o24).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.2).rev (h8.1).rev (by decide) lw)
  have h13 : Link f (3, 2) (5, 5) ∧ Link f (3, 2) (0, 0) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 2) q → q = (5, 5) ∨ q = (0, 0) ∨ q = (0, 4) ∨ q = (1, 5) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h5.1).rev (h10.1).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o2 o78 (by decide) lw)
  have h14 : Link f (3, 10) (5, 7) ∧ Link f (3, 10) (0, 12) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 10) q → q = (5, 7) ∨ q = (0, 12) ∨ q = (0, 8) ∨ q = (1, 7) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h6.1).rev (h10.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o72 o8 (by decide) lw)
  have o92 : Link f (1, 0) (4, 2) := outside p (by decide +kernel)
  have h15 : Link f (2, 5) (0, 2) ∧ Link f (2, 5) (5, 7) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 5) q → q = (0, 2) ∨ q = (5, 7) ∨ q = (0, 8) ∨ q = (4, 2) ∨ q = (4, 8) ∨ q = (5, 3) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h6.1).rev (h10.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o92).rev (o48).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o40).rev (o42).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h5.2).rev (h3.1).rev (by decide) lw)
  have o98 : Link f (1, 12) (4, 10) := outside p (by decide +kernel)
  have h16 : Link f (2, 7) (0, 10) ∧ Link f (2, 7) (5, 5) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (2, 7) q → q = (0, 10) ∨ q = (5, 5) ∨ q = (0, 4) ∨ q = (4, 4) ∨ q = (4, 10) ∨ q = (5, 9) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h5.1).rev (h10.1).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o32).rev (o34).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (o58).rev (o98).rev (by decide) lw)
    · subst w; exact False.elim (exclude p (h6.2).rev (h4.1).rev (by decide) lw)
  have o104 : Link f (1, 2) (4, 0) := outside p (by decide +kernel)
  have h17 : Link f (3, 5) (5, 2) ∧ Link f (3, 5) (0, 7) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 5) q → q = (5, 2) ∨ q = (0, 7) ∨ q = (0, 3) ∨ q = (1, 2) ∨ q = (1, 8) ∨ q = (5, 8) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h1.1).rev (h7.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o104 o32 (by decide) lw)
    · subst w; exact False.elim (exclude p o56 o58 (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.2).rev (h8.1).rev (by decide) lw)
  have o110 : Link f (1, 10) (4, 12) := outside p (by decide +kernel)
  have h18 : Link f (3, 7) (5, 10) ∧ Link f (3, 7) (0, 5) := by
    refine force p (high p (by decide)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (3, 7) q → q = (5, 10) ∨ q = (0, 5) ∨ q = (0, 9) ∨ q = (1, 4) ∨ q = (1, 10) ∨ q = (5, 4) := by decide +kernel
    rcases all w mw with yes|yes|bad|bad|bad|bad
    · exact .inl yes
    · exact .inr yes
    · subst w; exact False.elim (exclude p (h2.1).rev (h8.2).rev (by decide) lw)
    · subst w; exact False.elim (exclude p o48 o50 (by decide) lw)
    · subst w; exact False.elim (exclude p o42 o110 (by decide) lw)
    · subst w; exact False.elim (exclude p (h9.1).rev (h7.1).rev (by decide) lw)
  have h19 : Link f (5, 0) (2, 2) ∧ Link f (5, 0) (3, 3) := by
    refine force p (internal p (h11.2).rev (show Six.color (f 0) ≠ 1 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (5, 0) q → q = (2, 2) ∨ q = (3, 3) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  have h20 : Link f (5, 12) (2, 10) ∧ Link f (5, 12) (3, 9) := by
    refine force p (internal p (h12.2).rev (show Six.color (f 0) ≠ 1 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (5, 12) q → q = (2, 10) ∨ q = (3, 9) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  have h21 : Link f (1, 12) (4, 10) ∧ Link f (1, 12) (3, 9) := by
    refine force p (internal p o98 (show Six.color (f 0) ≠ 1 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (1, 12) q → q = (4, 10) ∨ q = (3, 9) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  have h22 : Link f (1, 0) (4, 2) ∧ Link f (1, 0) (3, 3) := by
    refine force p (internal p o92 (show Six.color (f 0) ≠ 1 from miss)) ?_
    intro w mw lw
    have all : ∀ q : V, Move (1, 0) q → q = (4, 2) ∨ q = (3, 3) := by decide +kernel
    rcases all w mw with yes|yes
    · exact .inl yes
    · exact .inr yes
  obtain ⟨r,s0⟩ := start p h19.1
  have s1 := advance p h19.1 h11.1 (by decide) s0
  have s2 := advance p h11.1 (h18.2).rev (by decide) s1
  have s3 := advance p (h18.2).rev h18.1 (by decide) s2
  have s4 := advance p h18.1 (h2.2).rev (by decide) s3
  have s5 := advance p (h2.2).rev h2.1 (by decide) s4
  have s6 := advance p h2.1 (h8.2).rev (by decide) s5
  have s7 := advance p (h8.2).rev h8.1 (by decide) s6
  have s8 := advance p h8.1 (h9.2).rev (by decide) s7
  have s9 := advance p (h9.2).rev h9.1 (by decide) s8
  have s10 := advance p h9.1 (h7.1).rev (by decide) s9
  have s11 := advance p (h7.1).rev h7.2 (by decide) s10
  have s12 := advance p h7.2 (h1.1).rev (by decide) s11
  have s13 := advance p (h1.1).rev h1.2 (by decide) s12
  have s14 := advance p h1.2 (h17.1).rev (by decide) s13
  have s15 := advance p (h17.1).rev h17.2 (by decide) s14
  have s16 := advance p h17.2 (h12.1).rev (by decide) s15
  have s17 := advance p (h12.1).rev (h20.1).rev (by decide) s16
  have s18 := advance p (h20.1).rev h20.2 (by decide) s17
  have s19 := advance p h20.2 (h21.2).rev (by decide) s18
  have s20 := advance p (h21.2).rev h21.1 (by decide) s19
  have s21 := advance p h21.1 (o58).rev (by decide) s20
  have s22 := advance p (o58).rev o56 (by decide) s21
  have s23 := advance p o56 (o50).rev (by decide) s22
  have s24 := advance p (o50).rev o48 (by decide) s23
  have s25 := advance p o48 (h22.1).rev (by decide) s24
  have s26 := advance p (h22.1).rev h22.2 (by decide) s25
  have s27 := advance p h22.2 (h19.2).rev (by decide) s26
  exact lt_irrefl _ s27.1

theorem impossible : ¬ HasZebraPath 6 13 75 := by
  rintro ⟨f,p⟩
  have a := need0 p
  have b := need1 p
  omega

theorem thirteen (m : ℕ) : Physical.existsPath 6 13 m ↔ m ≤ 74 := by
  rw [Physical.sameDomain]
  constructor
  · rintro ⟨f,p⟩
    by_contra! bad
    exact impossible ⟨_,path_shorten (by omega : 75 ≤ m) p⟩
  · intro h
    obtain ⟨_,p⟩ := ShortWidths.found13
    exact ⟨_,path_shorten h p⟩

#print axioms need0
#print axioms need1
#print axioms impossible
#print axioms thirteen
end Narrow
