module

public import Lemma039.SelectionSpec
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Filter LatinRectangle LatinPhase
noncomputable section
namespace LatinSelect

theorem primitive_lt {m : ℕ} (hm : 2 ≤ m) : B m < m^2 := by
  have h : prim m ⊂ box m := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    have h₀ : (0,0) ∈ box m := by simp [mem_box, show 0 < m by omega]
    have he := (mem_prim.mp (h h₀)).2
    simp only [content, Nat.gcd_zero_left] at he
    omega
  simpa [B, box, sq] using Finset.card_lt_card h

theorem has_rectangle {k n : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    Nonempty (Rectangle k n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let shift : Fin k → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  refine ⟨⟨fun i => Equiv.addRight (shift i), ?_⟩⟩
  intro u i j h
  change u + shift i = u + shift j at h
  exact Fin.ext (congrArg (@Fin.val n) (add_left_cancel h))

/-- A(k,n), on the original unnormalised score. Only feasible indices
    will be used for p ≥ 5. -/
def optimum (k n : ℕ) : ℝ :=
  sInf (Set.range (fun L : Rectangle k n => (imbalance L : ℝ)))

theorem attains {k n : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∃ L : Rectangle k n, (imbalance L : ℝ) = optimum k n ∧
      ∀ X : Rectangle k n, (imbalance L : ℝ) ≤ (imbalance X : ℝ) := by
  classical
  let : Finite (Rectangle k n) := Finite.of_injective Rectangle.pos (by
    rintro ⟨f,hf⟩ ⟨g,hg⟩ h
    change f = g at h
    subst g
    rfl)
  obtain ⟨X⟩ := has_rectangle hn hkn
  obtain ⟨L,_,hm⟩ := Set.exists_min_image Set.univ
    (fun R : Rectangle k n => (imbalance R : ℝ)) Set.finite_univ ⟨X,Set.mem_univ _⟩
  refine ⟨L, ?_, fun Y => hm Y (Set.mem_univ _)⟩
  unfold optimum
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨L,rfl⟩, by rintro _ ⟨Y,rfl⟩; exact hm Y (Set.mem_univ _)⟩

/-- Use the extended nonnegative reals for the actual limsup. A real
limsup without an upper-boundedness hypothesis could give a spurious
value when the sequence is unbounded. -/
def Estimate14 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ D : ℕ, D ≤ m^2 →
    limsup (fun p : ℕ =>
      let n := (m^2 + D) * ((p-1)/2)
      ENNReal.ofReal (optimum (B m * ((p-1)/2)) n / (n:ℝ)^3))
      (atTop ⊓ principal {p : ℕ | p.Prime}) ≤
    ENNReal.ofReal (5 * (B m:ℝ) * D / (3 * ((m^2 + D:ℕ):ℝ)^2))

theorem estimate_equiv : Estimate14 ↔ CopyRate := by
  constructor
  · intro h m hm D hD ε he
    let A := 5 * (B m:ℝ) * D / (3 * ((m^2 + D:ℕ):ℝ)^2)
    have ha : 0 ≤ A := by unfold A; positivity
    have ha' : ENNReal.ofReal A < ENNReal.ofReal (A+ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ he)
    obtain ⟨P,hP⟩ := eventually_atTop.1 (eventually_inf_principal.1
      (eventually_lt_of_limsup_lt ((h m hm D hD).trans_lt ha')))
    refine ⟨P, ?_⟩
    intro p hp hpr hp5
    have hp' : 0 < (p-1)/2 := by omega
    have hb : B m < m^2 + D := (primitive_lt hm).trans_le (Nat.le_add_right _ _)
    have hn : 0 < (m^2 + D) * ((p-1)/2) := Nat.mul_pos (Nat.zero_le _ |>.trans_lt hb) hp'
    obtain ⟨L,hL,_⟩ := attains hn (Nat.mul_le_mul_right _ hb.le)
    refine ⟨L, ?_⟩
    unfold score
    rw [hL]
    exact ((ENNReal.ofReal_lt_ofReal_iff (show 0 < A+ε by positivity)).mp (hP p hp hpr)).le
  · intro h m hm D hD
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have he : (0:ℝ) < ε := by exact_mod_cast hε
    obtain ⟨P,hP⟩ := h m hm D hD ε he
    refine limsup_le_of_le (h := ?_)
    apply eventually_inf_principal.2
    refine (eventually_ge_atTop (max P 5)).mono ?_
    intro p hp hpr
    have hp5 := (le_max_right _ _).trans hp
    obtain ⟨L,hL⟩ := hP p ((le_max_left _ _).trans hp) hpr hp5
    have hp' : 0 < (p-1)/2 := by omega
    have hb : B m < m^2 + D := (primitive_lt hm).trans_le (Nat.le_add_right _ _)
    have hn : 0 < (m^2 + D) * ((p-1)/2) := Nat.mul_pos (Nat.zero_le _ |>.trans_lt hb) hp'
    obtain ⟨Y,hY,hle⟩ := attains hn (Nat.mul_le_mul_right _ hb.le)
    have hh : score Y ≤ score L := div_le_div_of_nonneg_right (hle L) (by positivity)
    have hw := ENNReal.ofReal_le_ofReal (hh.trans hL)
    unfold score at hw
    rw [hY, ENNReal.ofReal_add (by positivity) he.le, ENNReal.ofReal_coe_nnreal] at hw
    exact hw

end LatinSelect
end
