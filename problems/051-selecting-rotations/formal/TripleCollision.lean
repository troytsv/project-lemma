import TripleHead

/-! Heads do not collide across different last indices. -/
namespace TriplePeriod
variable {n r b i k : ℕ} {f g : Check n} {U : Submodule Bit (Word n)}

private def Tail (f : Check n) (x : Word n) (d : ℕ) : Prop :=
  ∀ j, d ≤ j → f ((D n ^ j) x) = if j = 0 then 1 else 0

private def Avoid (g : Check n) (x : Word n) : Prop :=
  ∀ s, g (move s x) = 0 → s % 3 = 0

/-- Add a bit at index d, preserving the higher readings and every
shifted reading of the shorter check. -/
private theorem descend (hf : Head f r i) (hg : Head g b i) (d : ℕ) (small : d ≤ r-b)
    (x : Word n) (av : Avoid g x) (prior : Tail f x d) :
    ∃ y : Word n, Avoid g y ∧ Tail f y 0 := by
  induction d generalizing x with
  | zero => exact ⟨x,av,prior⟩
  | succ d ih =>
    let a := r - d
    let e := move (i+1) (spike n 0)
    let z := (D n ^ a) e
    have low : b < a := by unfold a; omega
    have high : d+a = r := by unfold a; omega
    have same : Avoid g (x+z) := by
      intro s h
      have no : g (move s z) = 0 := by
        unfold z
        rw [← D_move]
        exact hg.gone _ low _
      rw [map_add, map_add, no, add_zero] at h
      exact av s h
    by_cases ok : f ((D n ^ d) x) = if d = 0 then 1 else 0
    · refine ih (by omega) x av ?_
      intro j h
      rcases h.eq_or_lt with rfl|lt
      · exact ok
      · exact prior j lt
    · refine ih (by omega) (x+z) same ?_
      intro j h
      rw [map_add,map_add]
      unfold z
      rw [D_join]
      rcases h.eq_or_lt with rfl|lt
      · rw [high]
        have top : f ((D n ^ r) e) = 1 := hf.one
        rw [top]
        have flip : ∀ u v : Bit, u ≠ v → u + 1 = v := by decide
        exact flip _ _ ok
      · rw [hf.gone (j+a) (by omega), add_zero]
        exact prior j lt

private theorem stable {x : Word n} (h : Tail f x 0) : Tail f (move 3 x) 0 := by
  intro j hj
  rw [D_move]
  have w := h (j+1) (Nat.zero_le _)
  rw [D_succ, map_add, ite_eq_right (by omega)] at w
  exact (bit_cancel w).trans (h j hj)

private theorem repeat3 {x : Word n} (h : Tail f x 0) (s : ℕ) (e : s%3 = 0) :
    f (move s x) = 1 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero e
  clear e
  have hh : Tail f (move (3*q) x) 0 := by
    induction q with
    | zero => simpa using h
    | succ q ih =>
      rw [Nat.mul_succ, move_add, move_comm]
      exact stable ih
  simpa using hh 0 (Nat.zero_le 0)

theorem no_collision (cov : Covers U) (af : f ∈ U.dualAnnihilator)
    (ag : g ∈ U.dualAnnihilator) (hf : Head f r i) (hg : Head g b i) (lt : b < r) :
    False := by
  have av : Avoid g (probe n b i) := by
    intro s h
    rw [← probe_add, hg.zero] at h
    have := hg.small
    omega
  have prior : Tail f (probe n b i) (r-b) := by
    intro j h
    rw [ite_eq_right (by omega), probe, D_join]
    rcases (show r ≤ j+b by omega).eq_or_lt with e|e
    · rw [← e]
      exact (hf.zero i).mpr (Nat.mod_eq_of_lt hf.small)
    · exact hf.gone _ e _
  obtain ⟨x, avoid, tail⟩ := descend hf hg (r-b) le_rfl (probe n b i) av prior
  obtain ⟨s, hs⟩ := cov x
  have a := (Submodule.mem_dualAnnihilator f).mp af _ hs
  have b0 := (Submodule.mem_dualAnnihilator g).mp ag _ hs
  exact one_ne_zero ((repeat3 tail s (avoid s b0)).symm.trans a)

theorem same_phase (cov : Covers U) (af : f ∈ U.dualAnnihilator)
    (ag : g ∈ U.dualAnnihilator) (hf : Head f r i) (hg : Head g r k) :
    i = k := by
  obtain ⟨s, hs⟩ := cov (probe n r 0)
  have a := (Submodule.mem_dualAnnihilator f).mp af _ hs
  have b0 := (Submodule.mem_dualAnnihilator g).mp ag _ hs
  rw [← probe_add, hf.zero] at a
  rw [← probe_add, hg.zero] at b0
  exact a.symm.trans b0

end TriplePeriod
