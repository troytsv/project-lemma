import TraceWords

/- The two optima are inputs. Largest quantifies over actual competitors
   without assuming a numerical optimum or any repeated-column condition. -/
namespace ShortTrace.Cutoff
set_option autoImplicit false

def Largest {n q : Nat} (t : Nat) (C : Code n q) : Prop :=
  C.Nodup ∧ Traces C t ∧
    ∀ D : Code n q, D.Nodup → Traces D t → D.length ≤ C.length

def Forced (t q : Nat) : Prop :=
  ∀ C : Code (t + 2) q, Largest t C → ∃ i, ConstantAt C i

variable {t q : Nat}

-- Dividing by t+1 lowers the floor exactly when the remainder is below the old quotient.
-- For the two clipped maxima to differ, that quotient must also exceed one.
private theorem gap (t : Nat) (hq : 2 ≤ q) :
    bound (t + 1) q < bound t q ↔
      2 ≤ (q - 1) / t ∧ (q - 1) % t < (q - 1) / t := by
  have step : (q - 1) / (t + 1) < (q - 1) / t ↔
      (q - 1) % t < (q - 1) / t := by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t + 1 by omega), Nat.mul_add, Nat.mul_one]
    have h := Nat.mod_add_div' (q - 1) t
    omega
  rw [← step]
  unfold bound
  by_cases h : q ≤ q - 1 + (q - 1) / t
  · rw [Nat.max_eq_right h, Nat.max_lt]
    omega
  · have h' : q - 1 + (q - 1) / t ≤ q := by omega
    rw [Nat.max_eq_left h', Nat.max_lt]
    omega

private theorem avoiding (hmax : SecondMaximum) (hfree : NoConstantMaximum)
    (ht : 3 ≤ t) (hq : 2 ≤ q)
    (h : ¬ bound (t + 1) q < bound t q) :
    ∃ C : Code (t + 2) q, Largest t C ∧ NoConstant C ∧ C.length = bound t q := by
  obtain ⟨C, nd, tr, nc, size⟩ := (hfree t q ht hq).2
  have upper := (hmax t q ht (by omega)).1
  have le := upper C nd tr True.intro
  have eq : C.length = bound t q := by omega
  refine ⟨C, ⟨nd, tr, ?_⟩, nc, eq⟩
  intro D hd td
  rw [eq]
  exact upper D hd td True.intro

/-- The quantifier ranges over all maximum traceable codes of this length. -/
theorem criterion (hmax : SecondMaximum) (hfree : NoConstantMaximum)
    (ht : 3 ≤ t) (hq : 2 ≤ q) :
    Forced t q ↔ 2 ≤ (q - 1) / t ∧ (q - 1) % t < (q - 1) / t := by
  rw [← gap t hq]
  constructor
  · intro hf
    apply Classical.byContradiction
    intro h
    obtain ⟨C, large, nc, _⟩ := avoiding hmax hfree ht hq h
    obtain ⟨i, hi⟩ := hf C large
    exact nc i hi
  · intro h C large
    obtain ⟨nd, tr, dominates⟩ := large
    apply Classical.byContradiction
    intro no
    have nc : NoConstant C := fun i hi => no ⟨i, hi⟩
    have le := (hfree t q ht hq).1 C nd tr nc
    obtain ⟨D, hd, td, _, size⟩ := (hmax t q ht (by omega)).2
    have ge := dominates D hd td
    omega

private theorem leSquare (ht : 3 ≤ t) : t ≤ t ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.le_mul_of_pos_left t (by omega)

-- Division just below a square, including both of the last two alphabet tests.
private theorem below {d : Nat} (hd : 0 < d) (hle : d ≤ t) :
    (t ^ 2 - d) / t = t - 1 ∧ (t ^ 2 - d) % t = t - d := by
  have ht : 0 < t := by omega
  have hr : t - d < t := by omega
  have form : t ^ 2 - d = t - d + t * (t - 1) := by
    rw [Nat.pow_two, Nat.mul_sub, Nat.mul_one]
    have self := Nat.le_mul_of_pos_left t ht
    omega
  constructor
  · rw [form, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [form, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- The last exception is witnessed by a genuine optimum with no constant column. -/
theorem lastException (hmax : SecondMaximum) (hfree : NoConstantMaximum)
    (ht : 3 ≤ t) :
    ∃ C : Code (t + 2) (t ^ 2),
      Largest t C ∧ NoConstant C ∧ C.length = t ^ 2 + t - 2 := by
  have hs := leSquare ht
  have hq : 2 ≤ t ^ 2 := by omega
  obtain ⟨hd, hr⟩ := below (t := t) (d := 1) (by decide) (by omega)
  have h : ¬ bound (t + 1) (t ^ 2) < bound t (t ^ 2) := by
    rw [gap t hq, hd, hr]
    omega
  obtain ⟨C, large, nc, size⟩ := avoiding hmax hfree ht hq h
  refine ⟨C, large, nc, ?_⟩
  rw [size]
  unfold bound
  rw [hd, Nat.max_def]
  split <;> omega

/-- Every alphabet from B onwards forces a constant column exactly for these B. -/
theorem eventual (hmax : SecondMaximum) (hfree : NoConstantMaximum)
    (ht : 3 ≤ t) (B : Nat) :
    (∀ q : Nat, B ≤ q → Forced t q) ↔ t ^ 2 + 1 ≤ B := by
  constructor
  · intro hf
    by_cases hb : B ≤ t ^ 2
    · obtain ⟨C, large, nc, _⟩ := lastException hmax hfree ht
      obtain ⟨i, hi⟩ := hf (t ^ 2) hb C large
      exact False.elim (nc i hi)
    · omega
  · intro hb q hq
    have hs := leSquare ht
    have ht' : 0 < t := by omega
    have hk : t ≤ (q - 1) / t := by
      rw [Nat.le_div_iff_mul_le ht', ← Nat.pow_two]
      omega
    apply (criterion hmax hfree ht (show 2 ≤ q by omega)).2
    exact ⟨by omega, Nat.lt_of_lt_of_le (Nat.mod_lt _ ht') hk⟩

/-- The single alphabet immediately before the last exception already forces it. -/
theorem beforeLast (hmax : SecondMaximum) (hfree : NoConstantMaximum)
    (ht : 3 ≤ t) : Forced t (t ^ 2 - 1) := by
  have hs := leSquare ht
  obtain ⟨hd, hr⟩ := below (t := t) (d := 2) (by decide) (by omega)
  apply (criterion hmax hfree ht (show 2 ≤ t ^ 2 - 1 by omega)).2
  rw [Nat.sub_sub, hd, hr]
  omega

-- This endpoint needs neither maximum hypothesis.
theorem unary (t : Nat) : Forced t 1 := by
  intro C _
  refine ⟨⟨0, by omega⟩, ?_⟩
  intro x _ y _
  have letters : ∀ a b : Fin 1, a = b := by decide
  exact letters _ _

example (hmax : SecondMaximum) (hfree : NoConstantMaximum) :
    ¬ Forced 3 6 ∧ Forced 3 7 ∧ Forced 3 8 ∧ ¬ Forced 3 9 ∧ Forced 3 10 := by
  rw [criterion hmax hfree (t := 3) (q := 6) (by decide) (by decide),
      criterion hmax hfree (t := 3) (q := 7) (by decide) (by decide),
      criterion hmax hfree (t := 3) (q := 8) (by decide) (by decide),
      criterion hmax hfree (t := 3) (q := 9) (by decide) (by decide),
      criterion hmax hfree (t := 3) (q := 10) (by decide) (by decide)]
  decide

end ShortTrace.Cutoff
