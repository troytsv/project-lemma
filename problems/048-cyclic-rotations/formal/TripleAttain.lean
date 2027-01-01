import TripleBasics

/-! Attainment by at most three successive binary differences, with a distinct
rotation for each check. The shift is chosen on the original cyclic word. -/

namespace TriplePeriod

noncomputable section

namespace Attain

variable {n M m : ℕ}

/-- Three consecutive values have even sum. A nonzero sequence therefore
contains the ordered pattern 1, 1, 0 at spacing M. -/
private theorem alignPhase (f : ℕ → Bit) (h : ∀ t, f (t + M + M) = f t + f (t + M)) :
    (∀ t, f t = 0) ∨ ∃ t, f t = 1 ∧ f (t + M) = 1 ∧ f (t + M + M) = 0 := by
  classical
  by_cases ho : ∃ t, f t = 1
  · right
    obtain ⟨t, ht⟩ := ho
    rcases bit_cases (f (t + M)) with hz | hu
    · have h₂ : f (t + M + M) = 1 := by rw [h t, ht, hz, add_zero]
      have h₃ : f (t + M + M + M) = 1 := by rw [h (t + M), hz, h₂, zero_add]
      refine ⟨t + M + M, h₂, h₃, ?_⟩
      rw [h (t + M + M), h₂, h₃, bit_self]
    · exact ⟨t, ht, hu, by rw [h t, ht, hu, bit_self]⟩
  · exact Or.inl fun t => (bit_cases (f t)).resolve_right fun he => ho ⟨t, he⟩

/-- Clear the last active check by choosing a phase. Adding three to the
shift changes the middle reading by C. Adding six changes only the first. -/
private theorem chooseShift (A B C : ℕ → Bit)
    (aM : ∀ t, A (t + M + M) = A t + A (t + M))
    (bM : ∀ t, B (t + M + M) = B t + B (t + M))
    (cM : ∀ t, C (t + M + M) = C t + C (t + M))
    (a3 : ∀ t, A (t + 3) = A t + B t)
    (b3 : ∀ t, B (t + 3) = B t + C t)
    (c3 : ∀ t, C (t + 3) = C t) :
    ∃ s, A s = 0 ∧ B (s + M) = 0 ∧ C (s + M + M) = 0 := by
  have finishAt (t : ℕ) (hb : B (t + M) = 0) (hc : C (t + M + M) = 0) (ho : C t = 1) :
      ∃ s, A s = 0 ∧ B (s + M) = 0 ∧ C (s + M + M) = 0 := by
    rcases bit_cases (A t) with hz | hu
    · exact ⟨t, hz, hb, hc⟩
    · refine ⟨t + 3 + 3, ?_, ?_, ?_⟩
      · rw [a3 (t + 3), a3 t, b3 t, ← add_assoc, add_assoc (A t) (B t) (B t),
          bit_self, add_zero, hu, ho, bit_self]
      · rw [show t + 3 + 3 + M = t + M + 3 + 3 by omega, b3 (t + M + 3),
          b3 (t + M), c3, add_assoc, bit_self, add_zero, hb]
      · rw [show t + 3 + 3 + M + M = t + M + M + 3 + 3 by omega, c3, c3, hc]
  rcases alignPhase C cM with cz | ⟨t, h₀, h₁, h₂⟩
  · rcases alignPhase B bM with bz | ⟨t, _, h₁, h₂⟩
    · rcases alignPhase A aM with az | ⟨t, _, _, h₂⟩
      · exact ⟨0, az 0, bz _, cz _⟩
      · exact ⟨t + M + M, h₂, bz _, cz _⟩
    · rcases bit_cases (A (t + M)) with hz | hu
      · exact ⟨t + M, hz, h₂, cz _⟩
      · refine ⟨t + M + 3, ?_, ?_, cz _⟩
        · rw [a3, hu, h₁, bit_self]
        · rw [show t + M + 3 + M = t + M + M + 3 by omega, b3, h₂, cz, zero_add]
  · rcases bit_cases (B (t + M)) with hz | hu
    · exact finishAt t hz h₂ h₀
    · apply finishAt (t + 3)
      · rw [show t + 3 + M = t + M + 3 by omega, b3, hu, h₁, bit_self]
      · rw [show t + 3 + M + M = t + M + M + 3 by omega, c3, h₂]
      · rw [c3, h₀]

/-- Each reading is a linear check on a rotated word. -/
private def checks (M m : ℕ) (u : Word n →ₗ[Bit] Bit) :
    Word n →ₗ[Bit] (Fin m → Bit) :=
  LinearMap.pi (φ := fun _ : Fin m => Bit) fun i =>
    (u.comp (D n ^ i.val)).comp (move (M * i.val))

private def sample (u : Word n →ₗ[Bit] Bit) (x : Word n) (j s : ℕ) : Bit :=
  u ((D n ^ j) (move s x))

private theorem sample_step (u : Word n →ₗ[Bit] Bit) (x : Word n) (j s : ℕ) :
    sample u x j (s + 3) = sample u x j s + sample u x (j + 1) s := by
  unfold sample
  rw [Nat.add_comm s 3, move_add 3 s, D_move 3 j, D_succ, map_add u,
    add_left_comm, bit_self, add_zero]

private theorem sample_cycle (u : Word n →ₗ[Bit] Bit) (x : Word n)
    (rotation : ∀ y, u (move (M + M) y) = u y + u (move M y)) (j s : ℕ) :
    sample u x j (s + M + M) = sample u x j s + sample u x j (s + M) := by
  unfold sample
  rw [Nat.add_assoc s M M, Nat.add_comm s (M + M), Nat.add_comm s M,
    move_add (M + M) s, move_add M s, D_move (M + M) j, D_move M j, rotation]

private theorem covers_checks (u : Word n →ₗ[Bit] Bit) (hm : m ≤ 3)
    (noLater : ∀ j, m ≤ j → ∀ x, u ((D n ^ j) x) = 0)
    (rotation : ∀ y, u (move (M + M) y) = u y + u (move M y)) :
    Covers (LinearMap.ker (checks M m u)) := by
  intro x
  have fixed : ∀ s, sample u x 2 (s + 3) = sample u x 2 s := by
    intro s
    have top : sample u x (2 + 1) s = 0 := noLater 3 hm (move s x)
    rw [sample_step, top, add_zero]
  obtain ⟨s, h₀, h₁, h₂⟩ := chooseShift (sample u x 0) (sample u x 1) (sample u x 2)
    (sample_cycle u x rotation 0) (sample_cycle u x rotation 1) (sample_cycle u x rotation 2)
    (sample_step u x 0) (sample_step u x 1) fixed
  refine ⟨s, ?_⟩
  rw [LinearMap.mem_ker]
  funext i
  change u ((D n ^ i.val) (move (M * i.val) (move s x))) = 0
  rw [move_comm (M * i.val) s, ← move_add]
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
    have hil := Nat.lt_of_lt_of_le i.isLt hm
    omega
  rcases hi with e | e | e
  · rw [e, Nat.mul_zero, Nat.add_zero]
    exact h₀
  · rw [e, Nat.mul_one]
    exact h₁
  · rw [e, Nat.mul_two, ← Nat.add_assoc]
    exact h₂

/-- Fill the slots from right to left. At slot j the translated witness
has value one there and vanishes in every slot already prescribed. -/
private theorem onto_checks (p : Period n M) (u : Word n →ₗ[Bit] Bit) (hm : m ≤ 3)
    (z : Word n) (top : u ((D n ^ (m - 1)) z) = 1)
    (noLater : ∀ j, m ≤ j → ∀ x, u ((D n ^ j) x) = 0) :
    Function.Surjective (checks M m u) := by
  intro y
  have fill (k : ℕ) (hk : k ≤ m) :
      ∃ x : Word n, ∀ i : Fin m, m ≤ i.val + k → checks M m u x i = y i := by
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      intro i hi
      exact False.elim (Nat.not_le_of_gt i.isLt hi)
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      let j : Fin m := ⟨m - (k + 1), by omega⟩
      have hj : j.val = m - (k + 1) := rfl
      have short : M * j.val ≤ n := by
        rw [p.length, Nat.mul_comm 3 M]
        exact Nat.mul_le_mul_left M (by omega)
      let v := move (n - M * j.val) z
      let w := (D n ^ k) v
      have hw (i : Fin m) :
          checks M m u w i = u ((D n ^ (i.val + k)) (move (M * i.val) v)) := by
        change u ((D n ^ i.val) (move (M * i.val) ((D n ^ k) v))) = _
        rw [← D_move (M * i.val) k, D_join]
      have diag : checks M m u w j = 1 := by
        have back : move (M * j.val) v = z := by
          change move (M * j.val) (move (n - M * j.val) z) = z
          rw [← move_add, Nat.add_sub_of_le short, self_shift]
        rw [hw j, back, show j.val + k = m - 1 by omega, top]
      refine ⟨x + (y j - checks M m u x j) • w, ?_⟩
      intro i hi
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases he : i = j
      · subst i
        rw [diag, mul_one, add_comm, sub_add_cancel]
      · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
        have hi' : m ≤ i.val + k := by omega
        rw [hw i, noLater _ hi', mul_zero, add_zero, hx i hi']
  obtain ⟨x, hx⟩ := fill m (le_refl m)
  exact ⟨x, funext fun i => hx i (by omega)⟩

/-- Compare positions zero and M. -/
private def chord (n M : ℕ) : Word n →ₗ[Bit] Bit :=
  LinearMap.proj (R := Bit) (φ := fun _ : ZMod n => Bit) 0 +
    LinearMap.proj (R := Bit) (φ := fun _ : ZMod n => Bit) (M : ZMod n)

private theorem chord_move (M s : ℕ) (x : Word n) :
    chord n M (move s x) = x (s : ZMod n) + x ((s + M : ℕ) : ZMod n) := by
  change x (0 + (s : ZMod n)) + x ((M : ZMod n) + s) = _
  rw [zero_add, Nat.cast_add, add_comm (M : ZMod n)]

private theorem chord_cycle (p : Period n M) (x : Word n) :
    chord n M (move (M + M) x) = chord n M x + chord n M (move M x) := by
  have hl := p.length
  rw [chord_move M (M + M), chord_move M M, show M + M + M = n by omega,
    ZMod.natCast_self]
  change x ((M + M : ℕ) : ZMod n) + x 0 =
    (x 0 + x (M : ZMod n)) + (x (M : ZMod n) + x ((M + M : ℕ) : ZMod n))
  rw [← add_assoc, add_assoc (x 0) (x (M : ZMod n)) (x (M : ZMod n)),
    bit_self, add_zero, add_comm]

private theorem away (s : ℕ) (hs : 0 < s) (small : s < n) :
    spike n 0 (s : ZMod n) = 0 := by
  have nonzero : (s : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg (fun a : ZMod n => a.val) h
    change (s : ZMod n).val = (0 : ZMod n).val at hv
    rw [ZMod.val_natCast_of_lt small, ZMod.val_zero] at hv
    omega
  unfold spike
  rw [Nat.cast_zero, ite_eq_right nonzero]

/-- The largest case reads the spike only at 0, M, 6 and M+6. -/
private theorem short_test (p : Period n M) (sizes : M = 1 ∨ M = 2 ∨ 4 ≤ M) :
    chord n M ((D n ^ (min M 3 - 1)) (spike n 0)) = 1 := by
  have hn := p.length
  have hp := p.nz
  have start : chord n M (spike n 0) = 1 := by
    change spike n 0 0 + spike n 0 (M : ZMod n) = 1
    have h₀ : spike n 0 0 = 1 := by
      unfold spike
      rw [Nat.cast_zero, ite_eq_left rfl]
    rw [h₀, away (n := n) M hp (by omega), add_zero]
  have blank (s : ℕ) (hs : 0 < s) (lt : s + M < n) :
      chord n M (move s (spike n 0)) = 0 := by
    rw [chord_move, away (n := n) s hs (by omega),
      away (n := n) (s + M) (by omega) lt, zero_add]
  rcases sizes with h | h | h
  · rw [show min M 3 - 1 = 0 by omega, pow_zero]
    exact start
  · rw [show min M 3 - 1 = 1 by omega, pow_one, D_apply, map_add,
      blank 3 (by decide) (by omega), zero_add, start]
  · have sq : (D n ^ 2) (spike n 0) = move 6 (spike n 0) + spike n 0 := diffPow 1 _
    rw [show min M 3 - 1 = 2 by omega, sq, map_add,
      blank 6 (by decide) (by omega), zero_add, start]

private theorem construct [NeZero n] (p : Period n M)
    (sizes : M = 1 ∨ M = 2 ∨ 4 ≤ M) :
    ∃ U : Submodule Bit (Word n), Covers U ∧ Module.finrank Bit U + min M 3 = n := by
  let m := min M 3
  have hm : m ≤ 3 := Nat.min_le_right M 3
  have hm₀ : 0 < m := Nat.lt_min.mpr ⟨p.nz, by decide⟩
  let f := chord n M
  have probe : f ((D n ^ (m - 1)) (spike n 0)) = 1 := short_test p sizes
  have hf : f ≠ 0 := by
    intro h
    rw [h] at probe
    exact zero_ne_one probe
  obtain ⟨r, _, ⟨z, hz⟩, stop⟩ := lastIndex p f hf
  have hr : m - 1 ≤ r := by
    by_contra h
    exact one_ne_zero (probe.symm.trans (stop (m - 1) (by omega) (spike n 0)))
  let d := r + 1 - m
  let u := f.comp (D n ^ d)
  have top : u ((D n ^ (m - 1)) z) = 1 := by
    change f ((D n ^ d) ((D n ^ (m - 1)) z)) = 1
    rw [D_join, show d + (m - 1) = r by omega]
    exact (bit_cases _).resolve_left hz
  have noLater (j : ℕ) (hj : m ≤ j) (y : Word n) : u ((D n ^ j) y) = 0 := by
    change f ((D n ^ d) ((D n ^ j) y)) = 0
    rw [D_join]
    exact stop (d + j) (by omega) y
  have cyc (y : Word n) : u (move (M + M) y) = u y + u (move M y) := by
    change f ((D n ^ d) (move (M + M) y)) =
      f ((D n ^ d) y) + f ((D n ^ d) (move M y))
    rw [D_move (M + M) d, D_move M d]
    exact chord_cycle p _
  let F := checks M m u
  refine ⟨LinearMap.ker F, covers_checks u hm noLater cyc, ?_⟩
  have onto : Function.Surjective F := onto_checks p u hm z top noLater
  let : Field Bit := Field.ofIsUnitOrEqZero (fun b => by
    rcases bit_cases b with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl isUnit_one)
  have dims := F.finrank_range_add_finrank_ker
  have size : Module.finrank Bit (Word n) = n := by
    change Module.finrank Bit (ZMod n → Bit) = n
    rw [Module.finrank_pi, ZMod.card]
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_fin_fun, size] at dims
  rw [Nat.add_comm]
  exact dims

end Attain

/-- The stated codimension is attained by the common kernel of rotated differences. -/
theorem attained (a : ℕ) :
    ∃ U : Submodule Bit (Word (3 * 2 ^ a)), Covers U ∧
      Module.finrank Bit U + min (2 ^ a) 3 = 3 * 2 ^ a := by
  apply Attain.construct (periodPow a)
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
    cases a with
    | zero => exact Or.inr (Or.inl rfl)
    | succ a =>
      have hp := (periodPow a).nz
      right
      right
      rw [pow_succ, pow_succ]
      omega

end

end TriplePeriod
